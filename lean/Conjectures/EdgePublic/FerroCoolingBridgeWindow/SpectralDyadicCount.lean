import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralProdRep
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralTwoColor

/-
Dyadic per-irrep eigenvalue counting (Ar3)-(Ar4) on arbitrary open 3D boxes
and on the periodic 3D torus, plus torus low-energy End_J and VPerm bounds,
for FerroCoolingBridgeWindow.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Matrix
open scoped Classical ComplexOrder

open Conjectures.EdgePublic.FerroThermalTraceUniformBound (ferroC ferroC_pos)

/-! ### Eigenvalue-count helpers for representations -/

/-- Equivalent unitary representations have identical group-algebra eigenvalue counts. -/
lemma eigCount_evalAlg_of_equiv {G : Type*} [Group G] [Fintype G]
    {ρ₁ ρ₂ : URep G} (heqv : URep.EquivRep ρ₁ ρ₂)
    {a : G → ℝ} (hsym : ∀ g : G, a g⁻¹ = a g) (thresh : ℝ) :
    eigCount (URep.evalAlg_isHermitian ρ₁ hsym) thresh =
      eigCount (URep.evalAlg_isHermitian ρ₂ hsym) thresh := by
  obtain ⟨U, hU1, hU2, hUint⟩ := heqv
  have hdim_eq : ρ₁.dim = ρ₂.dim := by
    have htr1 : (Uᴴ * U).trace = (ρ₁.dim : ℂ) := by rw [hU1]; simp
    have htr2 : (U * Uᴴ).trace = (ρ₂.dim : ℂ) := by rw [hU2]; simp
    have htr_eq : (ρ₁.dim : ℂ) = (ρ₂.dim : ℂ) := by rw [← htr1, Matrix.trace_mul_comm, htr2]
    exact Nat.cast_injective htr_eq
  have hconj : URep.evalAlg ρ₁ a = Uᴴ * URep.evalAlg ρ₂ a * U := by
    have hint : U * URep.evalAlg ρ₁ a = URep.evalAlg ρ₂ a * U := by
      unfold URep.evalAlg
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun g _ => by
        rw [Matrix.mul_smul, Matrix.smul_mul, hUint g]
    calc URep.evalAlg ρ₁ a = 1 * URep.evalAlg ρ₁ a := (Matrix.one_mul _).symm
      _ = Uᴴ * (U * URep.evalAlg ρ₁ a) := by rw [← Matrix.mul_assoc, hU1]
      _ = Uᴴ * URep.evalAlg ρ₂ a * U := by rw [hint, Matrix.mul_assoc]
  let H₂ := URep.evalAlg_isHermitian ρ₂ hsym
  let bVec : Fin ρ₂.dim → EuclideanSpace ℂ (Fin ρ₁.dim) :=
    fun j => WithLp.toLp 2 (Uᴴ *ᵥ (H₂.eigenvectorBasis j).ofLp)
  have horth : Orthonormal ℂ bVec := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (Uᴴ *ᵥ (H₂.eigenvectorBasis j₁).ofLp) ⬝ᵥ (Uᴴ *ᵥ (H₂.eigenvectorBasis j₂).ofLp) = _
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hU2, Matrix.vecMul_one]
    have ho := (orthonormal_iff_ite.mp H₂.eigenvectorBasis.orthonormal) j₁ j₂
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at ho
  let b : OrthonormalBasis (Fin ρ₂.dim) ℂ (EuclideanSpace ℂ (Fin ρ₁.dim)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      rw [Submodule.orthogonal_eq_bot_iff]
      have hd : Module.finrank ℂ (Submodule.span ℂ (Set.range bVec)) =
          Module.finrank ℂ (EuclideanSpace ℂ (Fin ρ₁.dim)) := by
        rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, ← hdim_eq]; simp
      exact Submodule.eq_top_of_finrank_eq hd)
  have heig : ∀ j, URep.evalAlg ρ₁ a *ᵥ (b j).ofLp = (H₂.eigenvalues j : ℂ) • (b j).ofLp := by
    intro j
    have hb : b j = bVec j := by simp only [b, OrthonormalBasis.mkOfOrthogonalEqBot, OrthonormalBasis.coe_mk]
    rw [hb]; dsimp only [bVec, WithLp.ofLp_toLp]
    have hmul_j : URep.evalAlg ρ₂ a *ᵥ (H₂.eigenvectorBasis j).ofLp =
        (H₂.eigenvalues j : ℂ) • (H₂.eigenvectorBasis j).ofLp := by
      ext r
      have hr := congr_fun (H₂.mulVec_eigenvectorBasis j) r
      simpa [Pi.smul_apply, Complex.real_smul] using hr
    rw [hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hmul_j, Matrix.mulVec_smul]
  exact eigCount_eq_card_eigenbasis (URep.evalAlg_isHermitian ρ₁ hsym) b H₂.eigenvalues heig thresh

/-- Distinct irreps that embed isometrically into `σ` have summed eigenvalue count at most
`eigCount σ` and count at most `dim End(σ)`. -/
lemma sum_eigCount_irrRep_le_of_embed {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (σ : URep G) {a : G → ℝ} (hsym : ∀ g : G, a g⁻¹ = a g) (thresh : ℝ)
    (S : Finset (Fin (URep.irrCount G)))
    (hS : ∀ k ∈ S, ∃ Ψ : Matrix (Fin σ.dim) (Fin (URep.irrRep G k).dim) ℂ,
      Ψᴴ * Ψ = 1 ∧ ∀ g : G, σ.mat g * Ψ = Ψ * (URep.irrRep G k).mat g) :
    (∑ k ∈ S, eigCount (URep.evalAlg_isHermitian (URep.irrRep G k) hsym) thresh ≤
      eigCount (URep.evalAlg_isHermitian σ hsym) thresh) ∧
    S.card ≤ Module.finrank ℂ (URep.EndRep σ) := by
  let D : URep.IsoDecomp σ := Classical.choice (URep.exists_isoDecomp σ)
  have hex_j : ∀ k : {k // k ∈ S}, ∃ j : Fin D.len, URep.EquivRep (URep.irrRep G k.1) (D.irrep j) := by
    intro ⟨k, hk⟩
    obtain ⟨Ψ, hΨ_orth, hΨ_int⟩ := hS k hk
    have hne0 : ∃ j : Fin D.len, ∃ c : Fin (D.mult j), (D.embed j c)ᴴ * Ψ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hΨ0 : Ψ = 0 := by
        calc Ψ = 1 * Ψ := (Matrix.one_mul _).symm
          _ = (∑ j : Fin D.len, ∑ c : Fin (D.mult j), D.embed j c * (D.embed j c)ᴴ) * Ψ := by
                rw [D.complete]
          _ = ∑ j : Fin D.len, ∑ c : Fin (D.mult j), D.embed j c * ((D.embed j c)ᴴ * Ψ) := by
                simp only [Matrix.sum_mul, Matrix.mul_assoc]
          _ = 0 := Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => by
                rw [hall j c, Matrix.mul_zero]
      have h10 := congrArg (fun M : Matrix (Fin (URep.irrRep G k).dim) (Fin (URep.irrRep G k).dim) ℂ =>
        M ⟨0, (URep.irrRep G k).dim_pos⟩ ⟨0, (URep.irrRep G k).dim_pos⟩) hΨ_orth
      rw [hΨ0, Matrix.mul_zero, Matrix.zero_apply, Matrix.one_apply_eq] at h10
      exact zero_ne_one h10
    obtain ⟨j, c, hjc⟩ := hne0
    refine ⟨j, ?_⟩
    by_contra hnot
    apply hjc
    refine URep.schur_hom_zero (URep.irrRep_isIrred G k) (D.irred j) hnot _ fun g => ?_
    have hEstar : (D.embed j c)ᴴ * σ.mat g = (D.irrep j).mat g * (D.embed j c)ᴴ := by
      have h1 := congrArg Matrix.conjTranspose (D.intertwine j c g⁻¹)
      simp only [Matrix.conjTranspose_mul] at h1
      rw [← σ.mat_inv, ← (D.irrep j).mat_inv, inv_inv] at h1
      exact h1
    calc ((D.embed j c)ᴴ * Ψ) * (URep.irrRep G k).mat g
        = (D.embed j c)ᴴ * (Ψ * (URep.irrRep G k).mat g) := by simp only [Matrix.mul_assoc]
      _ = (D.embed j c)ᴴ * (σ.mat g * Ψ) := by rw [← hΨ_int g]
      _ = ((D.embed j c)ᴴ * σ.mat g) * Ψ := by simp only [Matrix.mul_assoc]
      _ = (D.irrep j).mat g * ((D.embed j c)ᴴ * Ψ) := by rw [hEstar]; simp only [Matrix.mul_assoc]
  let φ : {k // k ∈ S} → Fin D.len := fun k => Classical.choose (hex_j k)
  have hφ_eqv : ∀ k : {k // k ∈ S}, URep.EquivRep (URep.irrRep G k.1) (D.irrep (φ k)) :=
    fun k => Classical.choose_spec (hex_j k)
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ heq
    apply Subtype.ext
    by_contra hne
    have h1 := hφ_eqv k₁
    have h2 := hφ_eqv k₂
    rw [heq] at h1
    exact URep.irrRep_distinct G hne (h1.trans h2.symm)
  constructor
  · rw [URep.eigCount_evalAlg_isoDecomp σ D hsym thresh]
    calc ∑ k ∈ S, eigCount (URep.evalAlg_isHermitian (URep.irrRep G k) hsym) thresh
        = ∑ k : {k // k ∈ S}, eigCount (URep.evalAlg_isHermitian (URep.irrRep G k.1) hsym) thresh :=
          (Finset.sum_attach S _).symm
      _ = ∑ k : {k // k ∈ S}, eigCount (URep.evalAlg_isHermitian (D.irrep (φ k)) hsym) thresh :=
          Finset.sum_congr rfl fun k _ => eigCount_evalAlg_of_equiv (hφ_eqv k) hsym thresh
      _ ≤ ∑ k : {k // k ∈ S},
            D.mult (φ k) * eigCount (URep.evalAlg_isHermitian (D.irrep (φ k)) hsym) thresh :=
          Finset.sum_le_sum fun k _ => Nat.le_mul_of_pos_left _ (D.mult_pos (φ k))
      _ = ∑ j ∈ Finset.univ.image φ,
            D.mult j * eigCount (URep.evalAlg_isHermitian (D.irrep j) hsym) thresh :=
          (Finset.sum_image (f := fun j : Fin D.len =>
            D.mult j * eigCount (URep.evalAlg_isHermitian (D.irrep j) hsym) thresh)
            (fun a _ b _ h => hφ_inj h)).symm
      _ ≤ ∑ j : Fin D.len,
            D.mult j * eigCount (URep.evalAlg_isHermitian (D.irrep j) hsym) thresh :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · rw [D.finrank_end_eq]
    have h1 : S.card ≤ D.len := by
      have hcard := Fintype.card_le_of_injective φ hφ_inj
      simpa [Fintype.card_coe] using hcard
    have h2 : D.len ≤ ∑ j : Fin D.len, D.mult j ^ 2 := by
      calc D.len = ∑ _j : Fin D.len, 1 := by simp
        _ ≤ ∑ j : Fin D.len, D.mult j ^ 2 := Finset.sum_le_sum fun j _ => by
            have hp : 1 ≤ D.mult j := D.mult_pos j
            nlinarith
    exact h1.trans h2

/-- Existence of a word attaining any color-count profile `nu : Fin N → ℕ` summing to `|X| = N`. -/
lemma exists_word_of_sum_eq {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}
    (hcard : Fintype.card X = N) (nu : Fin N → ℕ) (hsum : ∑ c : Fin N, nu c = N) :
    Nonempty (WeightWord X N nu) := by
  let L : List (Fin N) := (List.finRange N).flatMap fun c => List.replicate (nu c) c
  have hlen : L.length = N := by
    have h1 : L.length = ((List.finRange N).map nu).sum := by
      dsimp only [L]
      rw [List.length_flatMap]
      congr 1
      exact List.map_congr_left fun c _ => List.length_replicate
    have h2 : ((List.finRange N).map nu).sum = ∑ c : Fin N, nu c :=
      (Fin.sum_univ_def nu).symm
    rw [h1, h2, hsum]
  have hcount : ∀ c : Fin N, L.count c = nu c := by
    intro c
    have hgen : ∀ (xs : List (Fin N)), xs.Nodup →
        (xs.flatMap fun a => List.replicate (nu a) a).count c = if c ∈ xs then nu c else 0 := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.count_append, ih hnd.2]
        by_cases hca : c = a
        · subst hca
          simp only [List.mem_cons, true_or, ↓reduceIte, hnd.1, add_zero]
          simp [List.count_replicate]
        · have hrep : (List.replicate (nu a) a).count c = 0 := by
            simp [List.count_replicate, Ne.symm hca]
          simp [hrep, hca]
    have h1 := hgen (List.finRange N) (List.nodup_finRange N)
    simpa [L] using h1
  let e : X ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let w : FerroPermCmp.Word X N := fun x => L[(e x).val]'(by omega)
  refine ⟨⟨w, ?_⟩⟩
  funext c
  unfold FerroPermCmp.colorCount
  have h1 : (Finset.univ.filter fun x : X => w x = c).card =
      (Finset.univ.filter fun i : Fin N => L[i.val]'(by omega) = c).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hx ⊢; exact hx
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w, hi]⟩, by simp⟩
  rw [h1]
  have h2 : (Finset.univ.filter fun i : Fin N => L[i.val]'(by omega) = c).card = L.count c := by
    have h3 : ∀ (xs : List (Fin N)),
        (Finset.univ.filter fun i : Fin xs.length => xs[i.val] = c).card = xs.count c := by
      intro xs; induction xs with
      | nil => simp
      | cons a tl ih =>
        rw [List.count_cons, ← ih]
        have hsplit : (Finset.univ.filter fun i : Fin (a :: tl).length => (a :: tl)[i.val] = c).card =
            (if a = c then 1 else 0) +
            (Finset.univ.filter fun i : Fin tl.length => tl[i.val] = c).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          simp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
            List.getElem_cons_succ, Finset.card_eq_sum_ones, Finset.sum_filter]
          rfl
        rw [hsplit]
        by_cases hca : a = c
        · subst hca; simp [beq_self_eq_true, add_comm]
        · have hb : (a == c) = false := beq_false_of_ne hca
          simp [hca, hb]
    have h4 := h3 L
    rw [← h4]
    refine Finset.card_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext rfl⟩
  rw [h2, hcount c]

private lemma eigCount_le_exp_trace' {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (thresh : ℝ) :
    (eigCount hA thresh : ℝ) ≤
      Real.exp (t * thresh) * (hermFunc hA (fun x => Real.exp (-t * x))).trace.re := by
  rw [hermFunc_trace_re]
  have h1 : (eigCount hA thresh : ℝ) * Real.exp (-(t * thresh)) ≤
      ∑ i : Fin d, Real.exp (-t * hA.eigenvalues i) := by
    unfold eigCount
    calc ((Finset.univ.filter fun i : Fin d => hA.eigenvalues i ≤ thresh).card : ℝ) *
            Real.exp (-(t * thresh))
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin d => hA.eigenvalues i ≤ thresh),
            Real.exp (-(t * thresh)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => hA.eigenvalues i ≤ thresh),
            Real.exp (-t * hA.eigenvalues i) := by
            refine Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr ?_
            have hle := (Finset.mem_filter.mp hi).2
            nlinarith
      _ ≤ ∑ i : Fin d, Real.exp (-t * hA.eigenvalues i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (t * thresh)).le
  have hcancel : Real.exp (t * thresh) * ((eigCount hA thresh : ℝ) * Real.exp (-(t * thresh))) =
      (eigCount hA thresh : ℝ) := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have h2 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact h1.le
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

/-! ### Open-box per-irrep eigenvalue counting function `openBoxD` -/

/-- Per-irrep eigenvalue count `D(s0, s1, s2; s)` on an open 3D box `[0, s0) × [0, s1) × [0, s2)`:
each irrep of `Perm (BoxPt s0 s1 s2)` is counted with multiplicity 1 (sum of eigenvalue counts
`≤ s / r^2` over inequivalent irreps). -/
def openBoxD (s0 s1 s2 : ℕ) (s : ℝ) : ℕ :=
  ∑ k : Fin (URep.irrCount (Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2))),
    eigCount
      (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2)) k)
        (openBoxLapAlg_symm s0 s1 s2))
      (s / ((boxSide s0 s1 s2 : ℝ) ^ 2))

/-- Universal constant `C_ar4` in `(Ar4)` for open boxes and the periodic torus. -/
def C_ar4 : ℝ := 4 * ferroC + 2000000

lemma C_ar4_pos : 0 < C_ar4 := by
  unfold C_ar4; linarith [ferroC_pos]

/-- Master reduction of `openBoxD` and active irrep count to `GoodWeight s` weight spaces. -/
private lemma openBoxD_weight_reduction {s0 s1 s2 : ℕ}
    (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (hN : 1 ≤ s0 * s1 * s2)
    (hcard : Fintype.card (FerroPermCmp.BoxPt s0 s1 s2) = s0 * s1 * s2)
    {s : ℝ} (hs : 0 ≤ s) :
    (openBoxD s0 s1 s2 s ≤
      ∑ f : {f : Fin (s0 * s1 * s2) → Fin (s0 * s1 * s2 + 1) //
          f ∈ Finset.univ.filter fun g : Fin (s0 * s1 * s2) → Fin (s0 * s1 * s2 + 1) =>
            GoodWeight s (fun a => (g a).1)},
        eigCount (URep.evalAlg_isHermitian
          (weightRep (FerroPermCmp.BoxPt s0 s1 s2) hN (fun a => (f.1 a).1)
            (exists_word_of_sum_eq hcard _ (Finset.mem_filter.mp f.2).2.1))
          (openBoxLapAlg_symm s0 s1 s2)) (s / ((boxSide s0 s1 s2 : ℝ) ^ 2))) ∧
    ((Finset.univ.filter fun k : Fin (URep.irrCount (Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2))) =>
      0 < eigCount (URep.evalAlg_isHermitian
        (URep.irrRep (Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2)) k)
        (openBoxLapAlg_symm s0 s1 s2)) (s / ((boxSide s0 s1 s2 : ℝ) ^ 2))).card ≤
      ∑ f : {f : Fin (s0 * s1 * s2) → Fin (s0 * s1 * s2 + 1) //
          f ∈ Finset.univ.filter fun g : Fin (s0 * s1 * s2) → Fin (s0 * s1 * s2 + 1) =>
            GoodWeight s (fun a => (g a).1)},
        (tabSet (fun _ : FerroPermCmp.BoxPt s0 s1 s2 => (0 : Fin 1)) (fun a => (f.1 a).1)).card) := by
  let B := FerroPermCmp.BoxPt s0 s1 s2
  let N := s0 * s1 * s2
  let Gset := Finset.univ.filter fun f : Fin N → Fin (N + 1) => GoodWeight s (fun a => (f a).1)
  let Act := Finset.univ.filter fun k : Fin (URep.irrCount (Equiv.Perm B)) =>
    0 < eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm B) k)
      (openBoxLapAlg_symm s0 s1 s2)) (s / ((boxSide s0 s1 s2 : ℝ) ^ 2))
  have hassign : ∀ k : {k // k ∈ Act},
      ∃ f : {f // f ∈ Gset},
        ∃ Ψ : Matrix
            (Fin (weightRep B hN (fun a => (f.1 a).1)
              (exists_word_of_sum_eq hcard _ (Finset.mem_filter.mp f.2).2.1)).dim)
            (Fin (URep.irrRep (Equiv.Perm B) k.1).dim) ℂ,
          Ψᴴ * Ψ = 1 ∧
          ∀ σ : Equiv.Perm B,
            (weightRep B hN (fun a => (f.1 a).1)
              (exists_word_of_sum_eq hcard _ (Finset.mem_filter.mp f.2).2.1)).mat σ * Ψ =
              Ψ * (URep.irrRep (Equiv.Perm B) k.1).mat σ := by
    intro ⟨k, hk⟩
    have hpos := (Finset.mem_filter.mp hk).2
    obtain ⟨nu, Φ, hsum, hanti, hΦ_orth, hΦ_int, hΦ_wt, hΦ_top⟩ :=
      exists_irrep_topVec_embed hN hcard (URep.irrRep_isIrred (Equiv.Perm B) k)
    obtain ⟨w, hw_ne, hw_top, hw_E⟩ :=
      irrep_lowEnergy_exists_real_topVec hN (boxEdgeEnds (s0 := s0) (s1 := s1) (s2 := s2))
        Φ hΦ_orth hΦ_int hΦ_wt hΦ_top hpos
    have hgw : GoodWeight s nu := openBox_topVec_goodWeight hs0 hs1 hs2 hw_top hw_ne hanti hs hw_E
    have hleN : ∀ a : Fin N, nu a < N + 1 := fun a => by
      have h1 : nu a ≤ ∑ c : Fin N, nu c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      dsimp only [N] at *
      omega
    let f0 : Fin N → Fin (N + 1) := fun a => ⟨nu a, hleN a⟩
    have hf0_eq : (fun a => (f0 a).1) = nu := rfl
    have hf0_mem : f0 ∈ Gset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0_eq.symm ▸ hgw⟩
    let hne := exists_word_of_sum_eq hcard (fun a => (f0 a).1) (Finset.mem_filter.mp hf0_mem).2.1
    have hfac := weightRep_factor_embed hN (fun a => (f0 a).1) hne Φ hΦ_orth hΦ_int hΦ_wt
    exact ⟨⟨f0, hf0_mem⟩, _, hfac.1, hfac.2⟩
  let toF : {k // k ∈ Act} → {f // f ∈ Gset} := fun k => Classical.choose (hassign k)
  have htoF_spec : ∀ k : {k // k ∈ Act},
      ∃ Ψ : Matrix
          (Fin (weightRep B hN (fun a => ((toF k).1 a).1)
            (exists_word_of_sum_eq hcard _ (Finset.mem_filter.mp (toF k).2).2.1)).dim)
          (Fin (URep.irrRep (Equiv.Perm B) k.1).dim) ℂ,
        Ψᴴ * Ψ = 1 ∧
        ∀ σ : Equiv.Perm B,
          (weightRep B hN (fun a => ((toF k).1 a).1)
            (exists_word_of_sum_eq hcard _ (Finset.mem_filter.mp (toF k).2).2.1)).mat σ * Ψ =
            Ψ * (URep.irrRep (Equiv.Perm B) k.1).mat σ :=
    fun k => Classical.choose_spec (hassign k)
  -- For each `f : {f // f ∈ Gset}`, let `Fib f` be the fiber of `Act` mapping to `f`
  let Fib : {f // f ∈ Gset} → Finset (Fin (URep.irrCount (Equiv.Perm B))) := fun f =>
    Act.attach.filter (fun k => toF k = f) |>.image Subtype.val
  have hFib_embed : ∀ f : {f // f ∈ Gset},
      (∑ k ∈ Fib f, eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm B) k)
        (openBoxLapAlg_symm s0 s1 s2)) (s / ((boxSide s0 s1 s2 : ℝ) ^ 2)) ≤
        eigCount (URep.evalAlg_isHermitian
          (weightRep B hN (fun a => (f.1 a).1)
            (exists_word_of_sum_eq hcard _ (Finset.mem_filter.mp f.2).2.1))
          (openBoxLapAlg_symm s0 s1 s2)) (s / ((boxSide s0 s1 s2 : ℝ) ^ 2))) ∧
      (Fib f).card ≤ (tabSet (fun _ : B => (0 : Fin 1)) (fun a => (f.1 a).1)).card := by
    intro f
    let hne := exists_word_of_sum_eq hcard (fun a => (f.1 a).1) (Finset.mem_filter.mp f.2).2.1
    have hS : ∀ k ∈ Fib f,
        ∃ Ψ : Matrix (Fin (weightRep B hN (fun a => (f.1 a).1) hne).dim)
            (Fin (URep.irrRep (Equiv.Perm B) k).dim) ℂ,
          Ψᴴ * Ψ = 1 ∧ ∀ σ : Equiv.Perm B,
            (weightRep B hN (fun a => (f.1 a).1) hne).mat σ * Ψ =
              Ψ * (URep.irrRep (Equiv.Perm B) k).mat σ := by
      intro k hk
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
      have heq : toF k' = f := (Finset.mem_filter.mp hk').2
      have hspec := htoF_spec k'
      generalize toF k' = g at hspec heq
      subst heq
      exact hspec
    have hmain := sum_eigCount_irrRep_le_of_embed (weightRep B hN (fun a => (f.1 a).1) hne)
      (openBoxLapAlg_symm s0 s1 s2) (s / ((boxSide s0 s1 s2 : ℝ) ^ 2)) (Fib f) hS
    refine ⟨hmain.1, hmain.2.trans ?_⟩
    -- `EndRep (weightRep ...) = EndRep ((weightRep ...).restrict (partSubgroup (fun _ => 0)))`
    let P0 : B → Fin 1 := fun _ => 0
    have hfin_eq : Module.finrank ℂ (URep.EndRep (weightRep B hN (fun a => (f.1 a).1) hne)) ≤
        Module.finrank ℂ (URep.EndRep ((weightRep B hN (fun a => (f.1 a).1) hne).restrict (partSubgroup P0))) := by
      let incl : URep.EndRep (weightRep B hN (fun a => (f.1 a).1) hne) →ₗ[ℂ]
          URep.EndRep ((weightRep B hN (fun a => (f.1 a).1) hne).restrict (partSubgroup P0)) :=
        { toFun := fun T => ⟨T.1, fun σ => T.2 σ.1⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := incl) fun T₁ T₂ h => by
        have hval := congr_arg Subtype.val h
        exact Subtype.ext hval
    exact hfin_eq.trans (finrank_end_partSubgroup_le_tabCard hN P0
      (weightRepEmbed B hN (fun a => (f.1 a).1) hne)
      (weightRepEmbed_orth hN _ hne)
      (weightRepEmbed_intertwine hN _ hne)
      (weightRepEmbed_wt hN _ hne))
  have hFib_card : ∀ f : {f // f ∈ Gset},
      (Fib f).card = (Act.attach.filter fun k => toF k = f).card := fun f =>
    Finset.card_image_of_injective _ Subtype.val_injective
  have hFib_sum : ∀ (g : Fin (URep.irrCount (Equiv.Perm B)) → ℕ),
      ∑ k ∈ Act, g k = ∑ f : {f // f ∈ Gset}, ∑ k ∈ Fib f, g k := by
    intro g
    rw [← Finset.sum_attach Act g]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Act.attach) (t := Finset.univ) (g := toF)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
  constructor
  · have hopen_act : openBoxD s0 s1 s2 s =
        ∑ k ∈ Act, eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm B) k)
          (openBoxLapAlg_symm s0 s1 s2)) (s / ((boxSide s0 s1 s2 : ℝ) ^ 2)) := by
      unfold openBoxD
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
      simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
      exact hnot
    rw [hopen_act, hFib_sum]
    exact Finset.sum_le_sum fun f _ => (hFib_embed f).1
  · have h1 : Act.card = ∑ k ∈ Act, (1 : ℕ) := by simp
    rw [h1, hFib_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using (hFib_embed f).2

/-! ### Base cases of `(Ar4)`: small boxes `r ≤ 10` and small energies `s < 200` -/

private lemma openBoxD_le_of_r_le_10 {s0 s1 s2 : ℕ}
    (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (hr : boxSide s0 s1 s2 ≤ 10) {s : ℝ} (hs : 0 ≤ s) :
    (openBoxD s0 s1 s2 s : ℝ) ≤
      Real.exp (C_ar4 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
  let B := FerroPermCmp.BoxPt s0 s1 s2
  let N := s0 * s1 * s2
  have hN1 : 1 ≤ N := Nat.mul_pos (Nat.mul_pos hs0 hs1) hs2
  have hcard : Fintype.card B = N := by simp [B, FerroPermCmp.BoxPt, N, mul_assoc]
  have hs0_le : s0 ≤ 10 := le_trans (le_max_left _ _) hr
  have hs1_le : s1 ≤ 10 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hs2_le : s2 ≤ 10 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  have hN_le : N ≤ 1000 := by
    have h1 : s0 * s1 ≤ 10 * 10 := Nat.mul_le_mul hs0_le hs1_le
    exact (Nat.mul_le_mul h1 hs2_le).trans (by norm_num)
  let Gset := Finset.univ.filter fun f : Fin N → Fin (N + 1) => GoodWeight s (fun a => (f a).1)
  have hred := (openBoxD_weight_reduction hs0 hs1 hs2 hN1 hcard hs).1
  have hsum_dim : openBoxD s0 s1 s2 s ≤
      ∑ f : {f // f ∈ Gset}, Fintype.card (WeightWord B N (fun a => (f.1 a).1)) := by
    refine hred.trans (Finset.sum_le_sum fun f _ => ?_)
    exact eigCount_le_dim _ _
  have hcard_le_NN :
      ∑ f : {f // f ∈ Gset}, Fintype.card (WeightWord B N (fun a => (f.1 a).1)) ≤ N ^ N := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset {f // f ∈ Gset}) : Set {f // f ∈ Gset})
        (fun f => Finset.univ.filter fun w : FerroPermCmp.Word B N =>
          FerroPermCmp.colorCount w = fun a => (f.1 a).1) := by
      intro f₁ _ f₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w h1 h2
      have he1 := (Finset.mem_filter.mp h1).2
      have he2 := (Finset.mem_filter.mp h2).2
      apply hne; apply Subtype.ext; funext a; apply Fin.ext
      exact (congr_fun he1 a).symm.trans (congr_fun he2 a)
    have hterm : ∀ f : {f // f ∈ Gset},
        Fintype.card (WeightWord B N (fun a => (f.1 a).1)) =
        (Finset.univ.filter fun w : FerroPermCmp.Word B N =>
          FerroPermCmp.colorCount w = fun a => (f.1 a).1).card := fun f => by
      rw [Fintype.card_subtype]
    simp_rw [hterm]
    rw [← Finset.card_biUnion hdisj]
    calc (Finset.univ.biUnion _).card ≤ (Finset.univ : Finset (FerroPermCmp.Word B N)).card :=
          Finset.card_le_univ _
      _ = N ^ N := by simp [FerroPermCmp.Word, Fintype.card_fun, hcard]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNN_exp : ((N ^ N : ℕ) : ℝ) ≤ Real.exp 10000 := by
    rw [Nat.cast_pow, ← Real.exp_log (pow_pos hN_pos N)]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_pow]
    have hN_R : (N : ℝ) ≤ 1000 := by exact_mod_cast hN_le
    have hlogN : Real.log (N : ℝ) ≤ 10 := by
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by linarith
      have h2 := Real.log_le_log hN_pos h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith [log_two_le_one]
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    nlinarith [hN_R, hlogN, hlog_nn]
  have hD_le : (openBoxD s0 s1 s2 s : ℝ) ≤ Real.exp 10000 :=
    (by exact_mod_cast (hsum_dim.trans hcard_le_NN) : (openBoxD s0 s1 s2 s : ℝ) ≤ ((N ^ N : ℕ) : ℝ)).trans hNN_exp
  refine hD_le.trans (Real.exp_le_exp.mpr ?_)
  have h1s : (1 : ℝ) ≤ (1 + s) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlog : (1 / 2 : ℝ) ≤ Real.log (2 + s) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
  have hprod : (1 / 2 : ℝ) ≤ (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) := by nlinarith [h1s, hlog]
  have hCar : (20000 : ℝ) ≤ C_ar4 := by unfold C_ar4; linarith [ferroC_pos]
  nlinarith [hprod, hCar]

private lemma openBoxD_le_of_s_lt_200 {s0 s1 s2 : ℕ}
    (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    {s : ℝ} (hs : 0 ≤ s) (hs_lt : s < 200) :
    (openBoxD s0 s1 s2 s : ℝ) ≤
      Real.exp (C_ar4 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
  let B := FerroPermCmp.BoxPt s0 s1 s2
  let N := s0 * s1 * s2
  let r := boxSide s0 s1 s2
  have hN1 : 1 ≤ N := Nat.mul_pos (Nat.mul_pos hs0 hs1) hs2
  have hr1 : 1 ≤ r := le_trans hs0 (le_max_left _ _)
  have hcard : Fintype.card B = N := by simp [B, FerroPermCmp.BoxPt, N, mul_assoc]
  let Gset := Finset.univ.filter fun f : Fin N → Fin (N + 1) => GoodWeight s (fun a => (f a).1)
  have hred := (openBoxD_weight_reduction hs0 hs1 hs2 hN1 hcard hs).1
  have hterm_le : ∀ f : {f // f ∈ Gset},
      (eigCount (URep.evalAlg_isHermitian
        (weightRep B hN1 (fun a => (f.1 a).1)
          (exists_word_of_sum_eq hcard _ (Finset.mem_filter.mp f.2).2.1))
        (openBoxLapAlg_symm s0 s1 s2)) (s / ((r : ℝ) ^ 2)) : ℝ) ≤
      Real.exp (29000 + ferroC) := by
    intro f
    let nu : Fin N → ℕ := fun a => (f.1 a).1
    have hgw : GoodWeight s nu := (Finset.mem_filter.mp f.2).2
    let hne := exists_word_of_sum_eq hcard nu hgw.1
    have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hr1)
    have h1 := eigCount_le_exp_trace'
      (URep.evalAlg_isHermitian (weightRep B hN1 nu hne) (openBoxLapAlg_symm s0 s1 s2))
      hr2_pos.le (s / ((r : ℝ) ^ 2))
    have hmul_r2 : (r : ℝ) ^ 2 * (s / ((r : ℝ) ^ 2)) = s := mul_div_cancel₀ s hr2_pos.ne'
    rw [hmul_r2] at h1
    have h2 := weightRep_exp_trace_le_twoColor hN1 hcard
      (boxEdgeEnds (s0 := s0) (s1 := s1) (s2 := s2)) hgw.2.1 hgw.1 hne hr2_pos.le
    have hp_le_card : N - nu ⟨0, hN1⟩ ≤ Fintype.card B := by omega
    have h3 := openBox_twoColor_exp_trace_le hs0 hs1 hs2 (N - nu ⟨0, hN1⟩) hp_le_card
    have hp_le_2400 : N - nu ⟨0, hN1⟩ ≤ 2400 := by
      have hpR : ((N - nu ⟨0, hN1⟩ : ℕ) : ℝ) ≤ 12 * s := hgw.2.2.1 hN1
      have hlt : ((N - nu ⟨0, hN1⟩ : ℕ) : ℝ) < 2400 := by linarith
      exact le_of_lt (by exact_mod_cast hlt)
    have hpow_le : ((((N - nu ⟨0, hN1⟩) + 1) ^ (N - nu ⟨0, hN1⟩) : ℕ) : ℝ) ≤ Real.exp 28800 := by
      have hnat : ((N - nu ⟨0, hN1⟩) + 1) ^ (N - nu ⟨0, hN1⟩) ≤ 2401 ^ 2400 :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by norm_num) hp_le_2400)
      have hR : ((((N - nu ⟨0, hN1⟩) + 1) ^ (N - nu ⟨0, hN1⟩) : ℕ) : ℝ) ≤ (2401 : ℝ) ^ (2400 : ℕ) := by
        exact_mod_cast hnat
      refine hR.trans ?_
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2401 : ℝ) ^ (2400 : ℕ))]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_pow]
      have hlog2401 : Real.log 2401 ≤ 12 := by
        have hle : (2401 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
        have hl := Real.log_le_log (by norm_num) hle
        rw [Real.log_pow] at hl
        push_cast at hl
        have := log_two_le_one
        linarith
      push_cast; linarith
    have htr_nn : 0 ≤ (hermFunc
        (URep.evalAlg_isHermitian (twoColorSectorRep B (N - nu ⟨0, hN1⟩) hp_le_card)
          (openBoxLapAlg_symm s0 s1 s2))
        (fun x => Real.exp (-((r : ℝ) ^ 2) * x))).trace.re := by
      rw [hermFunc_trace_re]; exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have hcomb : (hermFunc
        (URep.evalAlg_isHermitian (weightRep B hN1 nu hne) (openBoxLapAlg_symm s0 s1 s2))
        (fun x => Real.exp (-((r : ℝ) ^ 2) * x))).trace.re ≤
        Real.exp 28800 * Real.exp ferroC :=
      h2.trans (mul_le_mul hpow_le h3 htr_nn (Real.exp_pos _).le)
    calc (eigCount _ _ : ℝ)
        ≤ Real.exp s * (Real.exp 28800 * Real.exp ferroC) :=
          h1.trans (mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le)
      _ = Real.exp (s + 28800 + ferroC) := by rw [← Real.exp_add, ← Real.exp_add, add_assoc]
      _ ≤ Real.exp (29000 + ferroC) := Real.exp_le_exp.mpr (by linarith)
  have hsum_R : (openBoxD s0 s1 s2 s : ℝ) ≤ (Gset.card : ℝ) * Real.exp (29000 + ferroC) := by
    have h1 : (openBoxD s0 s1 s2 s : ℝ) ≤
        ∑ f : {f // f ∈ Gset}, (eigCount (URep.evalAlg_isHermitian
          (weightRep B hN1 (fun a => (f.1 a).1)
            (exists_word_of_sum_eq hcard _ (Finset.mem_filter.mp f.2).2.1))
          (openBoxLapAlg_symm s0 s1 s2)) (s / ((r : ℝ) ^ 2)) : ℝ) := by
      exact_mod_cast hred
    calc (openBoxD s0 s1 s2 s : ℝ)
        ≤ ∑ _f : {f // f ∈ Gset}, Real.exp (29000 + ferroC) :=
          h1.trans (Finset.sum_le_sum fun f _ => hterm_le f)
      _ = (Gset.card : ℝ) * Real.exp (29000 + ferroC) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hG := fn3_weight_count_bound hN1 hs
  refine hsum_R.trans ((mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1s : (1 : ℝ) ≤ (1 + s) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlog : (1 / 2 : ℝ) ≤ Real.log (2 + s) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
  have hprod : (1 / 2 : ℝ) ≤ (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) := by nlinarith
  unfold C_ar4
  have hf := ferroC_pos
  nlinarith

/-! ### Elementary Hölder `3/4` inequality via double Cauchy-Schwarz -/

private lemma sum_rpow_three_fourths_le {M : ℕ} (f : Fin M → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ j : Fin M, (f j) ^ ((3 : ℝ) / 4)) ^ 4 ≤ (M : ℝ) * (∑ j : Fin M, f j) ^ 3 := by
  -- Step 1: `(∑ (f j)^(3/4))^2 = (∑ (f j)^(1/4) * (f j)^(1/2))^2 ≤ (∑ (f j)^(1/2)) * (∑ f j)`
  have h1 : (∑ j : Fin M, (f j) ^ ((3 : ℝ) / 4)) ^ 2 ≤
      (∑ j : Fin M, (f j) ^ ((1 : ℝ) / 2)) * (∑ j : Fin M, f j) := by
    have hsplit : ∀ j : Fin M, (f j) ^ ((3 : ℝ) / 4) =
        (f j) ^ ((1 : ℝ) / 4) * (f j) ^ ((1 : ℝ) / 2) := fun j => by
      by_cases hj : f j = 0
      · simp [hj]
      · rw [← Real.rpow_add (lt_of_le_of_ne (hf j) (Ne.symm hj))]; congr 1; norm_num
    simp_rw [hsplit]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun j => (f j) ^ ((1 : ℝ) / 4)) (fun j => (f j) ^ ((1 : ℝ) / 2))
    have hsq1 : ∀ j : Fin M, ((f j) ^ ((1 : ℝ) / 4)) ^ 2 = (f j) ^ ((1 : ℝ) / 2) := fun j => by
      rw [← Real.rpow_natCast ((f j) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul (hf j)]; congr 1; norm_num
    have hsq2 : ∀ j : Fin M, ((f j) ^ ((1 : ℝ) / 2)) ^ 2 = f j := fun j => by
      rw [← Real.rpow_natCast ((f j) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (hf j)]
      norm_num
    simpa only [hsq1, hsq2] using hcs
  -- Step 2: `(∑ (f j)^(1/2))^2 ≤ M * (∑ f j)`
  have h2 : (∑ j : Fin M, (f j) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (M : ℝ) * (∑ j : Fin M, f j) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun _ => (1 : ℝ)) (fun j => (f j) ^ ((1 : ℝ) / 2))
    have hsq2 : ∀ j : Fin M, ((f j) ^ ((1 : ℝ) / 2)) ^ 2 = f j := fun j => by
      rw [← Real.rpow_natCast ((f j) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (hf j)]
      norm_num
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsq2] using hcs
  have hS_nn : 0 ≤ ∑ j : Fin M, f j := Finset.sum_nonneg fun j _ => hf j
  have hA_nn : 0 ≤ ∑ j : Fin M, (f j) ^ ((3 : ℝ) / 4) :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hf j) _
  calc (∑ j : Fin M, (f j) ^ ((3 : ℝ) / 4)) ^ 4
      = ((∑ j : Fin M, (f j) ^ ((3 : ℝ) / 4)) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ j : Fin M, (f j) ^ ((1 : ℝ) / 2)) * (∑ j : Fin M, f j)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ j : Fin M, (f j) ^ ((1 : ℝ) / 2)) ^ 2 * (∑ j : Fin M, f j) ^ 2 := by ring
    _ ≤ ((M : ℝ) * (∑ j : Fin M, f j)) * (∑ j : Fin M, f j) ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = (M : ℝ) * (∑ j : Fin M, f j) ^ 3 := by ring

/-! ### Axis bisection geometry for the dyadic induction step `(Ar3)` -/

private def axisParts (a : ℕ) : ℕ := if 2 ≤ a then 2 else 1

private def axisLen (a : ℕ) (j : Fin (axisParts a)) : ℕ :=
  if 2 ≤ a then if j.1 = 0 then a / 2 else a - a / 2 else a

private def axisOff (a : ℕ) (j : Fin (axisParts a)) : ℕ :=
  if 2 ≤ a then if j.1 = 0 then 0 else a / 2 else 0

private def axisPiece (a : ℕ) (x : Fin a) : Fin (axisParts a) :=
  if h : 2 ≤ a then
    if x.1 < a / 2 then ⟨0, by simp [axisParts, h]⟩ else ⟨1, by simp [axisParts, h]⟩
  else ⟨0, by simp [axisParts, h]⟩

private lemma axisParts_pos (a : ℕ) : 1 ≤ axisParts a := by
  unfold axisParts; split_ifs <;> omega

private lemma axisParts_le_two (a : ℕ) : axisParts a ≤ 2 := by
  unfold axisParts; split_ifs <;> omega

private lemma axisLen_pos {a : ℕ} (ha : 1 ≤ a) (j : Fin (axisParts a)) : 1 ≤ axisLen a j := by
  unfold axisLen; split_ifs <;> omega

private lemma axisLen_le_six_elevenths {a r : ℕ} (ha : a ≤ r) (hr : 11 ≤ r)
    (j : Fin (axisParts a)) : 11 * axisLen a j ≤ 6 * r := by
  unfold axisLen; split_ifs <;> omega

private lemma axisPiece_val (a : ℕ) (x : Fin a) :
    (axisPiece a x).1 = if 2 ≤ a then if x.1 < a / 2 then 0 else 1 else 0 := by
  unfold axisPiece
  split_ifs <;> rfl

private def axisEquiv {a : ℕ} (j : Fin (axisParts a)) :
    Fin (axisLen a j) ≃ {x : Fin a // axisPiece a x = j} where
  toFun u := ⟨⟨axisOff a j + u.1, by
    have hu := u.2
    unfold axisLen at hu; unfold axisOff; split_ifs at hu ⊢ <;> omega⟩, by
    have hu := u.2
    have hj : j.1 < if 2 ≤ a then 2 else 1 := j.2
    apply Fin.ext
    rw [axisPiece_val]
    dsimp only
    unfold axisLen at hu; unfold axisOff
    split_ifs at hu hj ⊢ <;> omega⟩
  invFun x := ⟨x.1.1 - axisOff a j, by
    have hx := x.1.2
    have hp : j.1 = if 2 ≤ a then if x.1.1 < a / 2 then 0 else 1 else 0 :=
      (congr_arg Fin.val x.2).symm.trans (axisPiece_val a x.1)
    have hj : j.1 < if 2 ≤ a then 2 else 1 := j.2
    unfold axisLen axisOff
    split_ifs at hp hj ⊢ <;> omega⟩
  left_inv u := Fin.ext (by dsimp only; omega)
  right_inv x := Subtype.ext (Fin.ext (by
    dsimp only
    have hp : j.1 = if 2 ≤ a then if x.1.1 < a / 2 then 0 else 1 else 0 :=
      (congr_arg Fin.val x.2).symm.trans (axisPiece_val a x.1)
    have hj : j.1 < if 2 ≤ a then 2 else 1 := j.2
    unfold axisOff
    split_ifs at hp hj ⊢ <;> omega))

private lemma evalAlg_comap_openBoxLapAlg_quad {G : Type*} [Group G] {s0 s1 s2 : ℕ}
    (ρ : URep G) (f : Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2) →* G)
    (v : EuclideanSpace ℂ (Fin ρ.dim)) :
    (star v.ofLp ⬝ᵥ
      ((∑ g : Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2),
        (openBoxLapAlg s0 s1 s2 g : ℂ) • ρ.mat (f g)) *ᵥ v.ofLp)).re =
    (1 / 4 : ℝ) * ∑ e : BoxEdge s0 s1 s2,
      ‖ρ.actLin (f (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2)) v - v‖ ^ 2 := by
  have h := evalAlg_graphLapAlg_quad (ρ.comap f) (boxEdgeEnds (s0 := s0) (s1 := s1) (s2 := s2)) v
  have hM : (∑ g : Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2),
        (openBoxLapAlg s0 s1 s2 g : ℂ) • ρ.mat (f g)) =
      URep.evalAlg (ρ.comap f) (graphLapAlg (boxEdgeEnds (s0 := s0) (s1 := s1) (s2 := s2))) := by
    unfold URep.evalAlg
    refine Finset.sum_congr (by congr 1) fun g _ => ?_
    have hg : openBoxLapAlg s0 s1 s2 g =
        graphLapAlg (boxEdgeEnds (s0 := s0) (s1 := s1) (s2 := s2)) g := by
      unfold openBoxLapAlg graphLapAlg
      refine Finset.sum_congr (by congr 1) fun e _ => ?_
      by_cases h1 : g = 1 <;> by_cases h2 : g = Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2 <;>
        simp [h1, h2]
    rw [hg]
  have hL := congrArg (fun M => (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re) hM
  have hR : (1 / 4 : ℝ) * ∑ e : BoxEdge s0 s1 s2,
        ‖(ρ.comap f).actLin (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2) v - v‖ ^ 2 =
      (1 / 4 : ℝ) * ∑ e : BoxEdge s0 s1 s2,
        ‖ρ.actLin (f (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2)) v - v‖ ^ 2 := by
    refine congrArg ((1 / 4 : ℝ) * ·) ?_
    exact Finset.sum_congr (by congr 1) fun _ _ => rfl
  exact hL.trans (h.trans hR)

private lemma subbox_lap_dom {M s0 s1 s2 : ℕ}
    (a0 a1 a2 : Fin M → ℕ)
    (ρ : URep (Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2)))
    (φ : (∀ j : Fin M, Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j))) →*
      Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2))
    (liftEdge : (Σ j : Fin M, BoxEdge (a0 j) (a1 j) (a2 j)) → BoxEdge s0 s1 s2)
    (hlift_inj : Function.Injective liftEdge)
    (hφ_edge : ∀ (j : Fin M) (e : BoxEdge (a0 j) (a1 j) (a2 j)),
      φ (Pi.mulSingle (M := fun j => Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j))) j
        (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2)) =
      Equiv.swap (boxEdgeEnds (liftEdge ⟨j, e⟩)).1 (boxEdgeEnds (liftEdge ⟨j, e⟩)).2)
    (v : EuclideanSpace ℂ (Fin ρ.dim)) :
    (star v.ofLp ⬝ᵥ
      ((∑ j : Fin M, ∑ g : Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j)),
        (openBoxLapAlg (a0 j) (a1 j) (a2 j) g : ℂ) •
          (ρ.comap φ).mat (Pi.mulSingle
            (M := fun j => Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j))) j g)) *ᵥ v.ofLp)).re ≤
    (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) *ᵥ v.ofLp)).re := by
  have hL : (star v.ofLp ⬝ᵥ
      ((∑ j : Fin M, ∑ g : Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j)),
        (openBoxLapAlg (a0 j) (a1 j) (a2 j) g : ℂ) •
          (ρ.comap φ).mat (Pi.mulSingle
            (M := fun j => Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j))) j g)) *ᵥ v.ofLp)).re =
      (1 / 4 : ℝ) * ∑ j : Fin M, ∑ e : BoxEdge (a0 j) (a1 j) (a2 j),
        ‖ρ.actLin (Equiv.swap (boxEdgeEnds (liftEdge ⟨j, e⟩)).1
          (boxEdgeEnds (liftEdge ⟨j, e⟩)).2) v - v‖ ^ 2 := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let fj : Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j)) →*
        Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2) :=
      φ.comp (MonoidHom.mulSingle (fun j => Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j))) j)
    have hq := evalAlg_comap_openBoxLapAlg_quad ρ fj v
    have hsum_eq :
        (∑ g : Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j)),
          (openBoxLapAlg (a0 j) (a1 j) (a2 j) g : ℂ) •
            (ρ.comap φ).mat (Pi.mulSingle
              (M := fun j => Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j))) j g)) =
        ∑ g : Equiv.Perm (FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j)),
          (openBoxLapAlg (a0 j) (a1 j) (a2 j) g : ℂ) • ρ.mat (fj g) :=
      Finset.sum_congr rfl fun _ _ => rfl
    refine (congrArg (fun M => (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re) hsum_eq).trans ?_
    refine hq.trans ?_
    refine congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun e _ => ?_)
    have hsw : fj (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2) =
        Equiv.swap (boxEdgeEnds (liftEdge ⟨j, e⟩)).1 (boxEdgeEnds (liftEdge ⟨j, e⟩)).2 :=
      hφ_edge j e
    rw [hsw]
  have hR := evalAlg_comap_openBoxLapAlg_quad ρ (MonoidHom.id _) v
  have hRM : URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) =
      ∑ g : Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2),
        (openBoxLapAlg s0 s1 s2 g : ℂ) • ρ.mat ((MonoidHom.id _) g) := by
    unfold URep.evalAlg
    exact Finset.sum_congr (by congr 1) fun _ _ => rfl
  have hR' : (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) *ᵥ v.ofLp)).re =
      (1 / 4 : ℝ) * ∑ e : BoxEdge s0 s1 s2,
        ‖ρ.actLin (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2) v - v‖ ^ 2 :=
    (congrArg (fun M => (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re) hRM).trans hR
  rw [hL, hR']
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Fintype.sum_sigma (f := fun p : (Σ j : Fin M, BoxEdge (a0 j) (a1 j) (a2 j)) =>
    ‖ρ.actLin (Equiv.swap (boxEdgeEnds (liftEdge p)).1 (boxEdgeEnds (liftEdge p)).2) v - v‖ ^ 2)]
  rw [← Finset.sum_image (f := fun e : BoxEdge s0 s1 s2 =>
    ‖ρ.actLin (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2) v - v‖ ^ 2)
    (fun a _ b _ h => hlift_inj h)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-! ### Dyadic induction step `(Ar3)` and main theorem `(Ar4)` -/

set_option maxHeartbeats 800000 in
private lemma openBoxD_ind_step {s0 s1 s2 : ℕ}
    (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (hr : 11 ≤ boxSide s0 s1 s2) {s : ℝ} (hs : 200 ≤ s)
    (ih : ∀ {a0 a1 a2 : ℕ}, 1 ≤ a0 → 1 ≤ a1 → 1 ≤ a2 →
      boxSide a0 a1 a2 < boxSide s0 s1 s2 → ∀ {t : ℝ}, 0 ≤ t →
      (openBoxD a0 a1 a2 t : ℝ) ≤
        Real.exp (C_ar4 * (1 + t) ^ ((3 : ℝ) / 4) * Real.log (2 + t))) :
    (openBoxD s0 s1 s2 s : ℝ) ≤
      Real.exp (C_ar4 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
  let B := FerroPermCmp.BoxPt s0 s1 s2
  let N := s0 * s1 * s2
  let r := boxSide s0 s1 s2
  have hN1 : 1 ≤ N := Nat.mul_pos (Nat.mul_pos hs0 hs1) hs2
  have hcard : Fintype.card B = N := by simp [B, FerroPermCmp.BoxPt, N, mul_assoc]
  have hs0_le : s0 ≤ r := le_max_left _ _
  have hs1_le : s1 ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs2_le : s2 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs0_nn : 0 ≤ s := by linarith
  -- Sub-box index set `Fin M` (`1 ≤ M ≤ 8`)
  let Idx := Fin (axisParts s0) × Fin (axisParts s1) × Fin (axisParts s2)
  let M : ℕ := axisParts s0 * axisParts s1 * axisParts s2
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.mul_pos (axisParts_pos s0) (axisParts_pos s1)) (axisParts_pos s2)
  have hM8 : M ≤ 8 := by
    have h0 := axisParts_le_two s0
    have h1 := axisParts_le_two s1
    have h2 := axisParts_le_two s2
    have h01 : axisParts s0 * axisParts s1 ≤ 2 * 2 := Nat.mul_le_mul h0 h1
    exact (Nat.mul_le_mul h01 h2).trans (by norm_num)
  let eIdx : Fin M ≃ Idx := (Fintype.equivFinOfCardEq (by simp [M, Idx, mul_assoc])).symm
  let a0 : Fin M → ℕ := fun j => axisLen s0 (eIdx j).1
  let a1 : Fin M → ℕ := fun j => axisLen s1 (eIdx j).2.1
  let a2 : Fin M → ℕ := fun j => axisLen s2 (eIdx j).2.2
  have ha0 : ∀ j, 1 ≤ a0 j := fun j => axisLen_pos hs0 _
  have ha1 : ∀ j, 1 ≤ a1 j := fun j => axisLen_pos hs1 _
  have ha2 : ∀ j, 1 ≤ a2 j := fun j => axisLen_pos hs2 _
  let rj : Fin M → ℕ := fun j => boxSide (a0 j) (a1 j) (a2 j)
  have hrj_le : ∀ j, 11 * rj j ≤ 6 * r := fun j => by
    dsimp only [rj, boxSide]
    have h0 := axisLen_le_six_elevenths hs0_le hr (eIdx j).1
    have h1 := axisLen_le_six_elevenths hs1_le hr (eIdx j).2.1
    have h2 := axisLen_le_six_elevenths hs2_le hr (eIdx j).2.2
    rcases max_choice (a0 j) (max (a1 j) (a2 j)) with hm | hm
    · rw [hm]; exact h0
    · rw [hm]
      rcases max_choice (a1 j) (a2 j) with hm' | hm'
      · rw [hm']; exact h1
      · rw [hm']; exact h2
  have hrj_lt : ∀ j, rj j < r := fun j => by have := hrj_le j; omega
  have hrj_pos : ∀ j, 1 ≤ rj j := fun j => le_trans (ha0 j) (le_max_left _ _)
  -- Partition `P : B → Fin M` and sub-box bijections `eSub j : BoxPt (a0 j) (a1 j) (a2 j) ≃ {x : B // P x = j}`
  let P : B → Fin M := fun x => eIdx.symm (axisPiece s0 x.1, axisPiece s1 x.2.1, axisPiece s2 x.2.2)
  let Bj : Fin M → Type := fun j => FerroPermCmp.BoxPt (a0 j) (a1 j) (a2 j)
  let eSub : ∀ j : Fin M, Bj j ≃ {x : B // P x = j} := fun j =>
    { toFun := fun q =>
        let x0 := axisEquiv (eIdx j).1 q.1
        let x1 := axisEquiv (eIdx j).2.1 q.2.1
        let x2 := axisEquiv (eIdx j).2.2 q.2.2
        ⟨(x0.1, x1.1, x2.1), by
          simp only [P, x0.2, x1.2, x2.2, Prod.mk.eta, eIdx.symm_apply_apply]⟩
      invFun := fun x =>
        have hx : (axisPiece s0 x.1.1, axisPiece s1 x.1.2.1, axisPiece s2 x.1.2.2) = eIdx j := by
          have := congr_arg eIdx x.2; simpa [P] using this
        ((axisEquiv (eIdx j).1).symm ⟨x.1.1, congr_arg Prod.fst hx⟩,
         (axisEquiv (eIdx j).2.1).symm ⟨x.1.2.1, congr_arg (fun z => z.2.1) hx⟩,
         (axisEquiv (eIdx j).2.2).symm ⟨x.1.2.2, congr_arg (fun z => z.2.2) hx⟩)
      left_inv := fun ⟨q0, q1, q2⟩ => by
        dsimp only
        refine Prod.ext ((axisEquiv _).symm_apply_apply q0)
          (Prod.ext ((axisEquiv _).symm_apply_apply q1) ((axisEquiv _).symm_apply_apply q2))
      right_inv := fun ⟨⟨x0, x1, x2⟩, hx⟩ => by
        apply Subtype.ext
        dsimp only
        have hx' : (axisPiece s0 x0, axisPiece s1 x1, axisPiece s2 x2) = eIdx j := by
          have := congr_arg eIdx hx; simpa [P] using this
        have h0 := congr_arg Subtype.val ((axisEquiv (eIdx j).1).apply_symm_apply ⟨x0, congr_arg Prod.fst hx'⟩)
        have h1 := congr_arg Subtype.val ((axisEquiv (eIdx j).2.1).apply_symm_apply ⟨x1, congr_arg (fun z => z.2.1) hx'⟩)
        have h2 := congr_arg Subtype.val ((axisEquiv (eIdx j).2.2).apply_symm_apply ⟨x2, congr_arg (fun z => z.2.2) hx'⟩)
        exact Prod.ext h0 (Prod.ext h1 h2) }
  -- Group isomorphism `φ : (∀ j : Fin M, Perm (Bj j)) →* Perm B` with image `partSubgroup P`
  let Gj : Fin M → Type := fun j => Equiv.Perm (Bj j)
  let φ_fun : (∀ j : Fin M, Gj j) → Equiv.Perm B := fun g =>
    { toFun := fun x => (eSub (P x) (g (P x) ((eSub (P x)).symm ⟨x, rfl⟩))).1
      invFun := fun x => (eSub (P x) ((g (P x))⁻¹ ((eSub (P x)).symm ⟨x, rfl⟩))).1
      left_inv := fun x => by
        dsimp only
        set y := eSub (P x) (g (P x) ((eSub (P x)).symm ⟨x, rfl⟩))
        have hPy : P y.1 = P x := y.2
        have hcast : ∀ (j₁ j₂ : Fin M) (hj : j₁ = j₂) (z : {z : B // P z = j₁}),
            (eSub j₁ ((g j₁)⁻¹ ((eSub j₁).symm z))).1 =
            (eSub j₂ ((g j₂)⁻¹ ((eSub j₂).symm ⟨z.1, hj ▸ z.2⟩))).1 := by
          rintro j₁ _ rfl z; rfl
        rw [hcast (P y.1) (P x) hPy ⟨y.1, rfl⟩]
        have heq : (⟨y.1, hPy⟩ : {z : B // P z = P x}) = y := Subtype.ext rfl
        rw [heq, (eSub (P x)).symm_apply_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
          (eSub (P x)).apply_symm_apply]
      right_inv := fun x => by
        dsimp only
        set y := eSub (P x) ((g (P x))⁻¹ ((eSub (P x)).symm ⟨x, rfl⟩))
        have hPy : P y.1 = P x := y.2
        have hcast : ∀ (j₁ j₂ : Fin M) (hj : j₁ = j₂) (z : {z : B // P z = j₁}),
            (eSub j₁ (g j₁ ((eSub j₁).symm z))).1 =
            (eSub j₂ (g j₂ ((eSub j₂).symm ⟨z.1, hj ▸ z.2⟩))).1 := by
          rintro j₁ _ rfl z; rfl
        rw [hcast (P y.1) (P x) hPy ⟨y.1, rfl⟩]
        have heq : (⟨y.1, hPy⟩ : {z : B // P z = P x}) = y := Subtype.ext rfl
        rw [heq, (eSub (P x)).symm_apply_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
          (eSub (P x)).apply_symm_apply] }
  let φ : (∀ j : Fin M, Gj j) →* Equiv.Perm B :=
    { toFun := φ_fun
      map_one' := by
        refine Equiv.ext fun x => ?_
        change (eSub (P x) ((1 : Equiv.Perm (Bj (P x))) ((eSub (P x)).symm ⟨x, rfl⟩))).1 = x
        rw [Equiv.Perm.one_apply, (eSub (P x)).apply_symm_apply]
      map_mul' := fun g₁ g₂ => by
        refine Equiv.ext fun x => ?_
        change (eSub (P x) ((g₁ (P x) * g₂ (P x)) ((eSub (P x)).symm ⟨x, rfl⟩))).1 =
          (eSub (P (φ_fun g₂ x)) (g₁ (P (φ_fun g₂ x)) ((eSub (P (φ_fun g₂ x))).symm ⟨φ_fun g₂ x, rfl⟩))).1
        set y := eSub (P x) (g₂ (P x) ((eSub (P x)).symm ⟨x, rfl⟩))
        have hPy : P y.1 = P x := y.2
        have hcast : ∀ (j₁ j₂ : Fin M) (hj : j₁ = j₂) (z : {z : B // P z = j₁}),
            (eSub j₁ (g₁ j₁ ((eSub j₁).symm z))).1 =
            (eSub j₂ (g₁ j₂ ((eSub j₂).symm ⟨z.1, hj ▸ z.2⟩))).1 := by
          rintro j₁ _ rfl z; rfl
        change _ = (eSub (P y.1) (g₁ (P y.1) ((eSub (P y.1)).symm ⟨y.1, rfl⟩))).1
        rw [hcast (P y.1) (P x) hPy ⟨y.1, rfl⟩]
        have heq : (⟨y.1, hPy⟩ : {z : B // P z = P x}) = y := Subtype.ext rfl
        rw [heq, (eSub (P x)).symm_apply_apply]; rfl }
  have hφ_mem : ∀ g : ∀ j : Fin M, Gj j, φ g ∈ partSubgroup P := fun g x => (eSub (P x) _).2
  have hφ_surj : ∀ σ : partSubgroup P, ∃ g : ∀ j : Fin M, Gj j, φ g = σ.1 := by
    intro σ
    let g : ∀ j : Fin M, Gj j := fun j =>
      (eSub j).trans ((Equiv.Perm.subtypePerm σ.1 fun x => by simp [σ.2 x]).trans (eSub j).symm)
    refine ⟨g, ?_⟩
    refine Equiv.ext fun x => ?_
    change (eSub (P x) ((eSub (P x)).symm ⟨σ.1 (eSub (P x) ((eSub (P x)).symm ⟨x, rfl⟩)).1, _⟩)).1 = σ.1 x
    rw [(eSub (P x)).apply_symm_apply, (eSub (P x)).apply_symm_apply]
  have hφ_swap : ∀ (j : Fin M) (u v : Bj j),
      φ (Pi.mulSingle (M := Gj) j (Equiv.swap u v)) = Equiv.swap (eSub j u).1 (eSub j v).1 := by
    intro j u v
    refine Equiv.ext fun x => ?_
    change (eSub (P x) ((Pi.mulSingle (M := Gj) j (Equiv.swap u v) (P x)) ((eSub (P x)).symm ⟨x, rfl⟩))).1 = _
    by_cases hPx : P x = j
    · have hcast : ∀ (j₁ j₂ : Fin M) (hj : j₁ = j₂) (z : {z : B // P z = j₁}) (p : ∀ k, Gj k),
          (eSub j₁ (p j₁ ((eSub j₁).symm z))).1 =
          (eSub j₂ (p j₂ ((eSub j₂).symm ⟨z.1, hj ▸ z.2⟩))).1 := by
        rintro j₁ _ rfl z p; rfl
      rw [hcast (P x) j hPx ⟨x, rfl⟩ (Pi.mulSingle (M := Gj) j (Equiv.swap u v)), Pi.mulSingle_eq_same]
      by_cases hxu : x = (eSub j u).1
      · have h1 : (eSub j).symm ⟨x, hPx⟩ = u := (eSub j).injective (Subtype.ext (by
          rw [(eSub j).apply_symm_apply]; exact hxu))
        rw [h1, Equiv.swap_apply_left, hxu, Equiv.swap_apply_left]
      · by_cases hxv : x = (eSub j v).1
        · have h1 : (eSub j).symm ⟨x, hPx⟩ = v := (eSub j).injective (Subtype.ext (by
            rw [(eSub j).apply_symm_apply]; exact hxv))
          rw [h1, Equiv.swap_apply_right, hxv, Equiv.swap_apply_right]
        · have hu' : (eSub j).symm ⟨x, hPx⟩ ≠ u := fun h => hxu (by
            have := congr_arg (fun q => (eSub j q).1) h; simpa using this)
          have hv' : (eSub j).symm ⟨x, hPx⟩ ≠ v := fun h => hxv (by
            have := congr_arg (fun q => (eSub j q).1) h; simpa using this)
          rw [Equiv.swap_apply_of_ne_of_ne hu' hv', (eSub j).apply_symm_apply,
            Equiv.swap_apply_of_ne_of_ne hxu hxv]
    · rw [Pi.mulSingle_eq_of_ne hPx, Equiv.Perm.one_apply, (eSub (P x)).apply_symm_apply]
      have hxu : x ≠ (eSub j u).1 := fun h => hPx (by rw [h, (eSub j u).2])
      have hxv : x ≠ (eSub j v).1 := fun h => hPx (by rw [h, (eSub j v).2])
      exact (Equiv.swap_apply_of_ne_of_ne hxu hxv).symm
  -- Lift each sub-box edge injectively into `BoxEdge s0 s1 s2`
  let liftEdge : (Σ j : Fin M, BoxEdge (a0 j) (a1 j) (a2 j)) → BoxEdge s0 s1 s2 := fun ⟨j, e⟩ =>
    ⟨((eSub j e.1.1).1, e.1.2), by
      refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
      · have hlt := e.2.1 h0
        change axisOff s0 (eIdx j).1 + e.1.1.1.1 + 1 < s0
        unfold a0 axisLen at hlt; unfold axisOff; split_ifs at hlt ⊢ <;> omega
      · have hlt := e.2.2.1 h1
        change axisOff s1 (eIdx j).2.1 + e.1.1.2.1.1 + 1 < s1
        unfold a1 axisLen at hlt; unfold axisOff; split_ifs at hlt ⊢ <;> omega
      · have hlt := e.2.2.2 h2
        change axisOff s2 (eIdx j).2.2 + e.1.1.2.2.1 + 1 < s2
        unfold a2 axisLen at hlt; unfold axisOff; split_ifs at hlt ⊢ <;> omega⟩
  have hlift_inj : Function.Injective liftEdge := by
    rintro ⟨j₁, e₁⟩ ⟨j₂, e₂⟩ heq
    have hp : (eSub j₁ e₁.1.1).1 = (eSub j₂ e₂.1.1).1 := congr_arg (fun z => z.1.1) heq
    have hd : e₁.1.2 = e₂.1.2 := congr_arg (fun z => z.1.2) heq
    have hj : j₁ = j₂ := by
      have h1 := (eSub j₁ e₁.1.1).2
      have h2 := (eSub j₂ e₂.1.1).2
      rw [hp] at h1; exact h1.symm.trans h2
    subst hj
    have hv : e₁.1.1 = e₂.1.1 := (eSub j₁).injective (Subtype.ext hp)
    have he : e₁ = e₂ := Subtype.ext (Prod.ext hv hd)
    subst he; rfl
  have hlift_ends : ∀ (j : Fin M) (e : BoxEdge (a0 j) (a1 j) (a2 j)),
      boxEdgeEnds (liftEdge ⟨j, e⟩) = ((eSub j (boxEdgeEnds e).1).1, (eSub j (boxEdgeEnds e).2).1) := by
    intro j ⟨⟨⟨q0, q1, q2⟩, d⟩, hd0, hd1, hd2⟩
    fin_cases d
    · dsimp only [liftEdge, boxEdgeEnds]
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceDIte]
      refine Prod.ext rfl (Prod.ext (Fin.ext (Nat.add_assoc _ _ _)) (Prod.ext rfl rfl))
    · dsimp only [liftEdge, boxEdgeEnds]
      simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceDIte]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext (Nat.add_assoc _ _ _)) rfl))
    · dsimp only [liftEdge, boxEdgeEnds]
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceDIte]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext (Nat.add_assoc _ _ _))))
  -- Sub-box Laplacians `a_j = openBoxLapAlg (a0 j) (a1 j) (a2 j)`
  let aj : ∀ j : Fin M, Gj j → ℝ := fun j => openBoxLapAlg (a0 j) (a1 j) (a2 j)
  have haj_sym : ∀ j g, aj j g⁻¹ = aj j g := fun j g => openBoxLapAlg_symm _ _ _ g
  -- For any `k ∈ Act`, compare `eigCount` via `eigCount_minimax` + `eigCount_pi_decomp`
  let Act := Finset.univ.filter fun k : Fin (URep.irrCount (Equiv.Perm B)) =>
    0 < eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm B) k)
      (openBoxLapAlg_symm s0 s1 s2)) (s / ((r : ℝ) ^ 2))
  let S_prod : ℕ :=
    ∑ τ : ∀ j : Fin M, Fin (URep.irrCount (Gj j)),
      ((Finset.univ : Finset (∀ j : Fin M, Fin (URep.irrRep (Gj j) (τ j)).dim)).filter fun e =>
        ∑ j : Fin M,
          (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j) ≤
          s / ((r : ℝ) ^ 2)).card
  have hk_bound : ∀ k ∈ Act,
      (eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm B) k)
        (openBoxLapAlg_symm s0 s1 s2)) (s / ((r : ℝ) ^ 2)) : ℝ) ≤
      Real.exp (13000 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) * (S_prod : ℝ) := by
    intro k hk
    let ρ := URep.irrRep (Equiv.Perm B) k
    let σ := ρ.comap φ
    let H_sub : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
      ∑ j : Fin M, ∑ g : Gj j, (aj j g : ℂ) • σ.mat (Pi.mulSingle j g)
    have hH_sub : H_sub.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j _ =>
        URep.evalAlg_isHermitian (σ.comap (MonoidHom.mulSingle Gj j)) (haj_sym j)
    have hdom : ∀ v : EuclideanSpace ℂ (Fin ρ.dim),
        (star v.ofLp ⬝ᵥ (H_sub *ᵥ v.ofLp)).re ≤
        (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) *ᵥ v.ofLp)).re := fun v =>
      subbox_lap_dom a0 a1 a2 ρ φ liftEdge hlift_inj
        (fun j e => by rw [hφ_swap j (boxEdgeEnds e).1 (boxEdgeEnds e).2, hlift_ends j e]) v
    have hmini := eigCount_minimax hH_sub (URep.evalAlg_isHermitian ρ (openBoxLapAlg_symm s0 s1 s2))
      hdom (s / ((r : ℝ) ^ 2))
    have hpi := URep.eigCount_pi_decomp M Gj σ aj haj_sym (s / ((r : ℝ) ^ 2))
    have hend_le : Module.finrank ℂ (URep.EndRep σ) ≤
        Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) := by
      let incl : URep.EndRep σ →ₗ[ℂ] URep.EndRep (ρ.restrict (partSubgroup P)) :=
        { toFun := fun T => ⟨T.1, fun τ => by
            obtain ⟨g, hg⟩ := hφ_surj τ
            have h1 := T.2 g
            simpa [σ, URep.comap, URep.restrict, hg] using h1⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := incl) fun T₁ T₂ h => by
        have hval := congr_arg Subtype.val h
        exact Subtype.ext hval
    have hcomb_nat : eigCount (URep.evalAlg_isHermitian ρ (openBoxLapAlg_symm s0 s1 s2)) (s / ((r : ℝ) ^ 2)) ≤
        Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) * S_prod :=
      (hmini.trans hpi).trans (Nat.mul_le_mul_right _ hend_le)
    have hcomb_R : (eigCount (URep.evalAlg_isHermitian ρ (openBoxLapAlg_symm s0 s1 s2)) (s / ((r : ℝ) ^ 2)) : ℝ) ≤
        (Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) : ℝ) * (S_prod : ℝ) := by
      exact_mod_cast hcomb_nat
    have hend_R := irrep_openBox_lowEnergy_end_bound hs0 hs1 hs2 hM1 P
      (URep.irrRep_isIrred (Equiv.Perm B) k) hs0_nn (Finset.mem_filter.mp hk).2
    have hcoeff : 20 * (M : ℝ) + 768 * (Real.log (2402 * (M : ℝ)) + 1) ≤ 13000 := by
      have hMR : (M : ℝ) ≤ 8 := by exact_mod_cast hM8
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hlogM : Real.log (2402 * (M : ℝ)) ≤ 15 := by
        have hle : 2402 * (M : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by linarith
        have hl := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at hl
        push_cast at hl
        have := log_two_le_one
        linarith
      linarith
    have hnn_f : 0 ≤ (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hend_R' : (Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) : ℝ) ≤
        Real.exp (13000 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) :=
      hend_R.trans (Real.exp_le_exp.mpr (by nlinarith))
    exact hcomb_R.trans (mul_le_mul_of_nonneg_right hend_R' (Nat.cast_nonneg _))
  -- Bound `Act.card ≤ exp(14000 * (1 + s)^(3/4) * log(2 + s))`
  have hAct_card : (Act.card : ℝ) ≤
      Real.exp (14000 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
    let Gset := Finset.univ.filter fun f : Fin N → Fin (N + 1) => GoodWeight s (fun a => (f a).1)
    have h1 : (Act.card : ℝ) ≤
        ∑ f : {f // f ∈ Gset}, ((tabSet (fun _ : B => (0 : Fin 1)) (fun a => (f.1 a).1)).card : ℝ) := by
      have hred2 : Act.card ≤
          ∑ f : {f // f ∈ Gset}, (tabSet (fun _ : B => (0 : Fin 1)) (fun a => (f.1 a).1)).card :=
        (openBoxD_weight_reduction hs0 hs1 hs2 hN1 hcard hs0_nn).2
      exact_mod_cast hred2
    have htab_le : ∀ f : {f // f ∈ Gset},
        ((tabSet (fun _ : B => (0 : Fin 1)) (fun a => (f.1 a).1)).card : ℝ) ≤
        Real.exp (11000 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
      intro f
      have hfn2 := fn2_tabCard_bound (by norm_num : 1 ≤ 1) hN1 hcard (fun _ : B => (0 : Fin 1))
        hs0_nn (Finset.mem_filter.mp f.2).2
      have hlog1 : Real.log 2402 ≤ 12 := by
        have hle : (2402 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
        have hl := Real.log_le_log (by norm_num) hle
        rw [Real.log_pow] at hl
        push_cast at hl
        have := log_two_le_one
        linarith
      have hnn_f : 0 ≤ (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
      refine hfn2.trans (Real.exp_le_exp.mpr ?_)
      push_cast; nlinarith
    have h2 : (Act.card : ℝ) ≤ (Gset.card : ℝ) *
        Real.exp (11000 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) :=
      h1.trans ((Finset.sum_le_sum fun f _ => htab_le f).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]))
    have hG := fn3_weight_count_bound hN1 hs0_nn
    refine h2.trans ((mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (by ring_nf; linarith)
  -- Bound `S_prod` by discretizing sub-box energies into integer tuples `t : Fin M → ℕ`
  let Bnd : ℕ := Nat.floor ((36 / 121 : ℝ) * s) + 8
  let Tset : Finset (Fin M → Fin (Bnd + 1)) :=
    Finset.univ.filter fun t => ∑ j : Fin M, (t j).1 ≤ Bnd
  have hS_prod_le : (S_prod : ℝ) ≤
      ∑ t ∈ Tset, ∏ j : Fin M, (openBoxD (a0 j) (a1 j) (a2 j) ((t j).1 : ℝ) : ℝ) := by
    have hnat : S_prod ≤ ∑ t ∈ Tset, ∏ j : Fin M, openBoxD (a0 j) (a1 j) (a2 j) ((t j).1 : ℝ) := by
      -- Express each `∏ j, openBoxD ...` as a sum over `τ` of products of `eigCount`
      have hprod_eq : ∀ t : Fin M → Fin (Bnd + 1),
          ∏ j : Fin M, openBoxD (a0 j) (a1 j) (a2 j) ((t j).1 : ℝ) =
          ∑ τ : ∀ j : Fin M, Fin (URep.irrCount (Gj j)),
            ((Finset.univ : Finset (∀ j : Fin M, Fin (URep.irrRep (Gj j) (τ j)).dim)).filter fun e =>
              ∀ j : Fin M,
                (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j) ≤
                  ((t j).1 : ℝ) / ((rj j : ℝ) ^ 2)).card := by
        intro t
        unfold openBoxD eigCount
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hcard_pi :
            (∏ j : Fin M, (Finset.univ.filter fun i : Fin (URep.irrRep (Gj j) (τ j)).dim =>
              (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues i ≤
                ((t j).1 : ℝ) / ((rj j : ℝ) ^ 2)).card) =
            (Fintype.piFinset fun j : Fin M => Finset.univ.filter fun i : Fin (URep.irrRep (Gj j) (τ j)).dim =>
              (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues i ≤
                ((t j).1 : ℝ) / ((rj j : ℝ) ^ 2)).card := (Fintype.card_piFinset _).symm
        change (∏ j : Fin M, (Finset.univ.filter fun i : Fin (URep.irrRep (Gj j) (τ j)).dim =>
              (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues i ≤
                ((t j).1 : ℝ) / ((rj j : ℝ) ^ 2)).card) = _
        rw [hcard_pi]; congr 1; ext e; simp [Fintype.mem_piFinset]
      simp_rw [hprod_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun τ _ => ?_
      -- Every `e` with `∑ j, λ_j(e j) ≤ s / r^2` falls into `t_j := Nat.ceil (r_j^2 * λ_j(e j))` in `Tset`!
      have heig_nn : ∀ (j : Fin M) (i : Fin (URep.irrRep (Gj j) (τ j)).dim),
          0 ≤ (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues i := by
        intro j i
        let hHj := URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)
        let v := hHj.eigenvectorBasis i
        have hq : (star v.ofLp ⬝ᵥ (URep.evalAlg (URep.irrRep (Gj j) (τ j)) (aj j) *ᵥ v.ofLp)).re =
            hHj.eigenvalues i := by
          rw [herm_quad_eq_sum_eigenvalues hHj v, Finset.sum_eq_single i]
          · have h1 : inner ℂ (hHj.eigenvectorBasis i) v = 1 := by
              simpa [v] using (orthonormal_iff_ite.mp hHj.eigenvectorBasis.orthonormal) i i
            simp [h1]
          · intro j' _ hj'
            have h0 : inner ℂ (hHj.eigenvectorBasis j') v = 0 := by
              simpa [v, hj'] using (orthonormal_iff_ite.mp hHj.eigenvectorBasis.orthonormal) j' i
            simp [h0]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hq]; exact evalAlg_graphLapAlg_quad_nonneg _ _ v
      have hcov : (Finset.univ.filter fun e : ∀ j : Fin M, Fin (URep.irrRep (Gj j) (τ j)).dim =>
            ∑ j : Fin M,
              (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j) ≤
              s / ((r : ℝ) ^ 2)) ⊆
          Tset.biUnion fun t => Finset.univ.filter fun e =>
            ∀ j : Fin M,
              (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j) ≤
                ((t j).1 : ℝ) / ((rj j : ℝ) ^ 2) := by
        intro e he
        have hsum_e := (Finset.mem_filter.mp he).2
        let tj_nat : Fin M → ℕ := fun j =>
          Nat.ceil (((rj j : ℝ) ^ 2) *
            (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j))
        have hsum_tj : ∑ j : Fin M, tj_nat j ≤ Bnd := by
          have hlt_each : ∀ j : Fin M, (tj_nat j : ℝ) <
              ((rj j : ℝ) ^ 2) *
                (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j) + 1 :=
            fun j => Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg _) (heig_nn j (e j)))
          have hrj_sq : ∀ j : Fin M, ((rj j : ℝ) ^ 2) ≤ (36 / 121 : ℝ) * ((r : ℝ) ^ 2) := fun j => by
            have h1 : (11 : ℝ) * (rj j : ℝ) ≤ 6 * (r : ℝ) := by exact_mod_cast hrj_le j
            have h2 : ((11 : ℝ) * (rj j : ℝ)) ^ 2 ≤ (6 * (r : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            nlinarith
          have hsum_R : ((∑ j : Fin M, tj_nat j : ℕ) : ℝ) < (36 / 121 : ℝ) * s + 8 := by
            rw [Nat.cast_sum]
            have hlt_sum : ∑ j : Fin M, (tj_nat j : ℝ) <
                ∑ j : Fin M, (((rj j : ℝ) ^ 2) *
                  (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j) + 1) := by
              refine Finset.sum_lt_sum_of_nonempty ?_ (fun j _ => hlt_each j)
              exact ⟨⟨0, hM1⟩, Finset.mem_univ _⟩
            have hbd_sum : ∑ j : Fin M, (((rj j : ℝ) ^ 2) *
                  (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j) + 1) ≤
                (36 / 121 : ℝ) * s + 8 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
              have hM_R : (M : ℝ) ≤ 8 := by exact_mod_cast hM8
              have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast (by omega : 0 < r))
              have hE : ∑ j : Fin M, ((rj j : ℝ) ^ 2) *
                    (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j) ≤
                  (36 / 121 : ℝ) * s := by
                calc ∑ j : Fin M, ((rj j : ℝ) ^ 2) *
                      (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j)
                    ≤ ∑ j : Fin M, ((36 / 121 : ℝ) * ((r : ℝ) ^ 2)) *
                      (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j) :=
                      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrj_sq j) (heig_nn j (e j))
                  _ = (36 / 121 : ℝ) * ((r : ℝ) ^ 2 * ∑ j : Fin M,
                      (URep.evalAlg_isHermitian (URep.irrRep (Gj j) (τ j)) (haj_sym j)).eigenvalues (e j)) := by
                      rw [← Finset.mul_sum]; ring
                  _ ≤ (36 / 121 : ℝ) * ((r : ℝ) ^ 2 * (s / ((r : ℝ) ^ 2))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_e hr2_pos.le) (by norm_num)
                  _ = (36 / 121 : ℝ) * s := by rw [mul_div_cancel₀ _ hr2_pos.ne']
              linarith
            linarith
          have hfl : (36 / 121 : ℝ) * s < (Nat.floor ((36 / 121 : ℝ) * s) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hlt_nat : ((∑ j : Fin M, tj_nat j : ℕ) : ℝ) < ((Bnd + 1 : ℕ) : ℝ) := by
            have hBnd_R : ((Bnd + 1 : ℕ) : ℝ) = (Nat.floor ((36 / 121 : ℝ) * s) : ℝ) + 9 := by
              dsimp only [Bnd]; push_cast; ring
            rw [hBnd_R]; linarith [hsum_R, hfl]
          exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_nat)
        let t0 : Fin M → Fin (Bnd + 1) := fun j =>
          ⟨tj_nat j, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum_tj)⟩
        refine Finset.mem_biUnion.mpr ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_tj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
        have hrj2_pos : (0 : ℝ) < (rj j : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hrj_pos j)
        rw [le_div_iff₀ hrj2_pos, mul_comm]
        exact Nat.le_ceil _
      exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  -- Apply IH to each `t ∈ Tset`
  have hprod_t : ∀ t ∈ Tset,
      (∏ j : Fin M, (openBoxD (a0 j) (a1 j) (a2 j) ((t j).1 : ℝ) : ℝ)) ≤
      Real.exp (0.82 * C_ar4 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
    intro t ht
    have hsum_t_nat : ∑ j : Fin M, (t j).1 ≤ Bnd := (Finset.mem_filter.mp ht).2
    have hsum_t_R : ∑ j : Fin M, ((t j).1 : ℝ) ≤ (36 / 121 : ℝ) * s + 8 := by
      have h1 : ((∑ j : Fin M, (t j).1 : ℕ) : ℝ) ≤ (Bnd : ℝ) := by exact_mod_cast hsum_t_nat
      have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (36 / 121 : ℝ) * s)
      rw [Nat.cast_sum] at h1
      dsimp only [Bnd] at h1; push_cast at h1; linarith
    have ht_le_s : ∀ j : Fin M, ((t j).1 : ℝ) ≤ s := fun j => by
      have h1 : ((t j).1 : ℝ) ≤ ∑ i : Fin M, ((t i).1 : ℝ) :=
        Finset.single_le_sum (f := fun i : Fin M => ((t i).1 : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
      linarith
    have hih_prod : ∏ j : Fin M, (openBoxD (a0 j) (a1 j) (a2 j) ((t j).1 : ℝ) : ℝ) ≤
        ∏ j : Fin M, Real.exp (C_ar4 * (1 + ((t j).1 : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
      refine Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => ?_
      refine (ih (ha0 j) (ha1 j) (ha2 j) (hrj_lt j) (Nat.cast_nonneg _)).trans (Real.exp_le_exp.mpr ?_)
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith [ht_le_s j])) ?_
      exact mul_nonneg C_ar4_pos.le (by positivity)
    refine hih_prod.trans ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum_1t : ∑ j : Fin M, (1 + ((t j).1 : ℝ)) ≤ 0.38 * (1 + s) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hM_R : (M : ℝ) ≤ 8 := by exact_mod_cast hM8
      linarith
    have hholder : ∑ j : Fin M, (1 + ((t j).1 : ℝ)) ^ ((3 : ℝ) / 4) ≤
        0.82 * (1 + s) ^ ((3 : ℝ) / 4) := by
      have h4 := sum_rpow_three_fourths_le (fun j : Fin M => 1 + ((t j).1 : ℝ)) (fun _ => by positivity)
      have hM_R : (M : ℝ) ≤ 8 := by exact_mod_cast hM8
      have h4_le : (∑ j : Fin M, (1 + ((t j).1 : ℝ)) ^ ((3 : ℝ) / 4)) ^ 4 ≤
          (0.82 * (1 + s) ^ ((3 : ℝ) / 4)) ^ 4 := by
        have hcube : (∑ j : Fin M, (1 + ((t j).1 : ℝ))) ^ 3 ≤ (0.38 * (1 + s)) ^ 3 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_1t 3
        have hrhs : (0.82 * (1 + s) ^ ((3 : ℝ) / 4)) ^ 4 = (0.82 : ℝ) ^ 4 * (1 + s) ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast ((1 + s) ^ ((3 : ℝ) / 4)), ← Real.rpow_mul (by linarith)]
          norm_num
        rw [hrhs]
        calc (∑ j : Fin M, (1 + ((t j).1 : ℝ)) ^ ((3 : ℝ) / 4)) ^ 4
            ≤ (M : ℝ) * (∑ j : Fin M, (1 + ((t j).1 : ℝ))) ^ 3 := h4
          _ ≤ 8 * (0.38 * (1 + s)) ^ 3 :=
              mul_le_mul hM_R hcube (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) 3) (by norm_num)
          _ = (8 * (0.38 : ℝ) ^ 3) * (1 + s) ^ 3 := by ring
          _ ≤ (0.82 : ℝ) ^ 4 * (1 + s) ^ 3 := by
              have h3 : (0 : ℝ) ≤ (1 + s) ^ 3 := by positivity
              nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4_le
    have hfac_eq : ∑ j : Fin M, C_ar4 * (1 + ((t j).1 : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (2 + s) =
        C_ar4 * Real.log (2 + s) * ∑ j : Fin M, (1 + ((t j).1 : ℝ)) ^ ((3 : ℝ) / 4) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac_eq]
    have hClog_nn : 0 ≤ C_ar4 * Real.log (2 + s) := mul_nonneg C_ar4_pos.le (Real.log_nonneg (by linarith))
    calc C_ar4 * Real.log (2 + s) * ∑ j : Fin M, (1 + ((t j).1 : ℝ)) ^ ((3 : ℝ) / 4)
        ≤ C_ar4 * Real.log (2 + s) * (0.82 * (1 + s) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hholder hClog_nn
      _ = 0.82 * C_ar4 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) := by ring
  have hTset_card : (Tset.card : ℝ) ≤ Real.exp (16 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
    have h1 : Tset.card ≤ (Bnd + 1) ^ M := by
      calc Tset.card ≤ (Finset.univ : Finset (Fin M → Fin (Bnd + 1))).card := Finset.card_le_univ _
        _ = (Bnd + 1) ^ M := by simp
    have h2 : (Tset.card : ℝ) ≤ (2 + s) ^ (16 : ℕ) := by
      have hBnd_le : ((Bnd + 1 : ℕ) : ℝ) ≤ (2 + s) ^ (2 : ℕ) := by
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (36 / 121 : ℝ) * s)
        dsimp only [Bnd]; push_cast; nlinarith
      have h1R : (Tset.card : ℝ) ≤ ((Bnd + 1 : ℕ) : ℝ) ^ M := by exact_mod_cast h1
      calc (Tset.card : ℝ) ≤ ((2 + s) ^ (2 : ℕ)) ^ M :=
            h1R.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hBnd_le M)
        _ = (2 + s) ^ (2 * M) := (pow_mul _ _ _).symm
        _ ≤ (2 + s) ^ (16 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
    refine h2.trans ?_
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 + s) ^ (16 : ℕ))]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_pow]
    have h1s : (1 : ℝ) ≤ (1 + s) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlog_nn : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by linarith)
    push_cast; nlinarith
  have hS_prod_exp : (S_prod : ℝ) ≤
      Real.exp ((16 + 0.82 * C_ar4) * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
    have h1 : (S_prod : ℝ) ≤ (Tset.card : ℝ) *
        Real.exp (0.82 * C_ar4 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) :=
      hS_prod_le.trans ((Finset.sum_le_sum hprod_t).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    refine h1.trans ((mul_le_mul_of_nonneg_right hTset_card (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (by ring_nf; linarith)
  -- Combine all factors for `openBoxD s0 s1 s2 s`
  have hopen_act : openBoxD s0 s1 s2 s =
      ∑ k ∈ Act, eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm B) k)
        (openBoxLapAlg_symm s0 s1 s2)) (s / ((r : ℝ) ^ 2)) := by
    unfold openBoxD; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
    simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
    exact hnot
  have hopen_R : (openBoxD s0 s1 s2 s : ℝ) ≤
      (Act.card : ℝ) * (Real.exp (13000 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) * (S_prod : ℝ)) := by
    rw [hopen_act, Nat.cast_sum]
    exact (Finset.sum_le_sum hk_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hprod_all : (openBoxD s0 s1 s2 s : ℝ) ≤
      Real.exp (14000 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) *
      (Real.exp (13000 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) *
        Real.exp ((16 + 0.82 * C_ar4) * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s))) :=
    hopen_R.trans (mul_le_mul hAct_card
      (mul_le_mul_of_nonneg_left hS_prod_exp (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  refine hprod_all.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hnn_f : 0 ≤ (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hcoef : (14000 : ℝ) + (13000 + (16 + 0.82 * C_ar4)) ≤ C_ar4 := by
    unfold C_ar4; linarith [ferroC_pos]
  nlinarith

/-- `(Ar4)` for arbitrary open 3D boxes `BoxPt s0 s1 s2` (`s0, s1, s2 ≥ 1`) and any `s ≥ 0`. -/
theorem openBoxD_bound {s0 s1 s2 : ℕ}
    (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) {s : ℝ} (hs : 0 ≤ s) :
    (openBoxD s0 s1 s2 s : ℝ) ≤
      Real.exp (C_ar4 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
  have hmain : ∀ (r : ℕ) {a0 a1 a2 : ℕ}, 1 ≤ a0 → 1 ≤ a1 → 1 ≤ a2 → boxSide a0 a1 a2 = r →
      ∀ {t : ℝ}, 0 ≤ t →
      (openBoxD a0 a1 a2 t : ℝ) ≤
        Real.exp (C_ar4 * (1 + t) ^ ((3 : ℝ) / 4) * Real.log (2 + t)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro a0 a1 a2 ha0 ha1 ha2 hside t ht
      by_cases hr10 : r ≤ 10
      · exact openBoxD_le_of_r_le_10 ha0 ha1 ha2 (hside.le.trans hr10) ht
      · by_cases ht200 : t < 200
        · exact openBoxD_le_of_s_lt_200 ha0 ha1 ha2 ht ht200
        · push Not at hr10 ht200
          exact openBoxD_ind_step ha0 ha1 ha2 (by omega) ht200
            (fun {_ _ _} hb0 hb1 hb2 hlt {_} htn => ih _ (hside ▸ hlt) hb0 hb1 hb2 rfl htn)
  exact hmain (boxSide s0 s1 s2) hs0 hs1 hs2 rfl hs

/-! ### Torus graph Laplacian, `(Ar4)` on the periodic torus, and torus low-energy interfaces -/

/-- Periodic 3D torus graph Laplacian in the group algebra of `Perm (X l)`. -/
def torusLapAlg (l : ℕ) : Equiv.Perm (X l) → ℝ :=
  graphLapAlg (fun e : E l => (e.1, tip e))

lemma torusLapAlg_symm (l : ℕ) (g : Equiv.Perm (X l)) :
    torusLapAlg l g⁻¹ = torusLapAlg l g :=
  graphLapAlg_symm _ g

/-- Per-irrep eigenvalue count `D_torus(l; s)` on the periodic 3D torus `X l`. -/
def torusD (l : ℕ) (s : ℝ) : ℕ :=
  ∑ k : Fin (URep.irrCount (Equiv.Perm (X l))),
    eigCount
      (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l))
      (s / (R l) ^ 2)

/-- Canonical vertex bijection between the open box `[0, l+3)^3` and the periodic torus `X l`. -/
def torusBoxEquiv (l : ℕ) : FerroPermCmp.BoxPt (l + 3) (l + 3) (l + 3) ≃ X l :=
  haveI : NeZero (l + 3) := ⟨by omega⟩
  { toFun := fun q i =>
      if i = 0 then (q.1.1 : ZMod (l + 3))
      else if i = 1 then (q.2.1.1 : ZMod (l + 3))
      else (q.2.2.1 : ZMod (l + 3))
    invFun := fun x =>
      (⟨(x 0).val, ZMod.val_lt _⟩, ⟨(x 1).val, ZMod.val_lt _⟩, ⟨(x 2).val, ZMod.val_lt _⟩)
    left_inv := fun ⟨a, b, c⟩ => by
      ext
      · simp [ZMod.val_natCast_of_lt a.2]
      · simp [ZMod.val_natCast_of_lt b.2]
      · simp [ZMod.val_natCast_of_lt c.2]
    right_inv := fun x => by
      funext i; fin_cases i <;> simp }

/-- Induced group isomorphism `Perm (BoxPt (l+3) (l+3) (l+3)) ≃* Perm (X l)`. -/
def torusBoxPermEquiv (l : ℕ) :
    Equiv.Perm (FerroPermCmp.BoxPt (l + 3) (l + 3) (l + 3)) ≃* Equiv.Perm (X l) where
  toEquiv := Equiv.permCongr (torusBoxEquiv l)
  map_mul' σ₁ σ₂ := by ext x; simp [Equiv.permCongr_apply]

/-- Quadratic form comparison: on any representation `ρ` of `Perm (X l)`, the torus Laplacian
dominates the open-box Laplacian pulled back via `torusBoxPermEquiv l`. -/
lemma torus_lap_dominates_openBox (l : ℕ) (ρ : URep (Equiv.Perm (X l)))
    (v : EuclideanSpace ℂ (Fin ρ.dim)) :
    (star v.ofLp ⬝ᵥ
      (URep.evalAlg (ρ.comap (torusBoxPermEquiv l).toMonoidHom)
        (openBoxLapAlg (l + 3) (l + 3) (l + 3)) *ᵥ v.ofLp)).re ≤
    (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (torusLapAlg l) *ᵥ v.ofLp)).re := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  let fE : BoxEdge (l + 3) (l + 3) (l + 3) → E l := fun e => (torusBoxEquiv l e.1.1, e.1.2)
  have hfE_inj : Function.Injective fE := by
    intro e₁ e₂ h
    exact Subtype.ext (Prod.ext ((torusBoxEquiv l).injective (congr_arg (fun p : E l => p.1) h))
      (congr_arg (fun p : E l => p.2) h))
  have hfE_tip : ∀ e : BoxEdge (l + 3) (l + 3) (l + 3),
      tip (fE e) = torusBoxEquiv l (boxEdgeEnds e).2 := by
    intro ⟨⟨⟨a, b, c⟩, d⟩, hd0, hd1, hd2⟩
    fin_cases d
    · funext i; fin_cases i <;> simp [tip, fE, torusBoxEquiv, boxEdgeEnds]
    · funext i; fin_cases i <;> simp [tip, fE, torusBoxEquiv, boxEdgeEnds]
    · funext i; fin_cases i <;> simp [tip, fE, torusBoxEquiv, boxEdgeEnds]
  have hfE_src : ∀ e : BoxEdge (l + 3) (l + 3) (l + 3),
      (fE e).1 = torusBoxEquiv l (boxEdgeEnds e).1 := by
    intro ⟨⟨⟨a, b, c⟩, d⟩, _, _, _⟩
    fin_cases d <;> simp [fE, boxEdgeEnds]
  have hL_quad := evalAlg_comap_openBoxLapAlg_quad ρ (torusBoxPermEquiv l).toMonoidHom v
  have hR_quad := evalAlg_graphLapAlg_quad ρ (fun e : E l => (e.1, tip e)) v
  have hLM : URep.evalAlg (ρ.comap (torusBoxPermEquiv l).toMonoidHom)
        (openBoxLapAlg (l + 3) (l + 3) (l + 3)) =
      ∑ g : Equiv.Perm (FerroPermCmp.BoxPt (l + 3) (l + 3) (l + 3)),
        (openBoxLapAlg (l + 3) (l + 3) (l + 3) g : ℂ) •
          ρ.mat ((torusBoxPermEquiv l).toMonoidHom g) := by
    unfold URep.evalAlg
    exact Finset.sum_congr (by congr 1) fun _ _ => rfl
  have hL_eq : (star v.ofLp ⬝ᵥ
      (URep.evalAlg (ρ.comap (torusBoxPermEquiv l).toMonoidHom)
        (openBoxLapAlg (l + 3) (l + 3) (l + 3)) *ᵥ v.ofLp)).re =
      (1 / 4 : ℝ) * ∑ e : BoxEdge (l + 3) (l + 3) (l + 3),
        ‖ρ.actLin ((torusBoxPermEquiv l).toMonoidHom
          (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2)) v - v‖ ^ 2 :=
    (congrArg (fun M => (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re) hLM).trans hL_quad
  rw [hL_eq]
  change _ ≤ (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (graphLapAlg (fun e : E l => (e.1, tip e))) *ᵥ v.ofLp)).re
  rw [hR_quad]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hterm : ∀ e : BoxEdge (l + 3) (l + 3) (l + 3),
      ‖ρ.actLin ((torusBoxPermEquiv l).toMonoidHom
        (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2)) v - v‖ ^ 2 =
      ‖ρ.actLin (Equiv.swap (fE e).1 (tip (fE e))) v - v‖ ^ 2 := by
    intro e
    have hsw : (torusBoxPermEquiv l).toMonoidHom (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2) =
        Equiv.swap (fE e).1 (tip (fE e)) := by
      rw [hfE_src e, hfE_tip e]
      ext z
      simp only [torusBoxPermEquiv, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk, Equiv.permCongr_apply]
      by_cases hz1 : z = torusBoxEquiv l (boxEdgeEnds e).1
      · subst hz1; simp
      · by_cases hz2 : z = torusBoxEquiv l (boxEdgeEnds e).2
        · subst hz2; simp
        · have h1 : (torusBoxEquiv l).symm z ≠ (boxEdgeEnds e).1 :=
            fun h => hz1 (by rw [← h, (torusBoxEquiv l).apply_symm_apply])
          have h2 : (torusBoxEquiv l).symm z ≠ (boxEdgeEnds e).2 :=
            fun h => hz2 (by rw [← h, (torusBoxEquiv l).apply_symm_apply])
          simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
    rw [hsw]
  simp_rw [hterm]
  rw [← Finset.sum_image (f := fun e : E l => ‖ρ.actLin (Equiv.swap e.1 (tip e)) v - v‖ ^ 2)
    (fun a _ b _ h => hfE_inj h)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

lemma torus_eigCount_le_openBox (l : ℕ) (ρ : URep (Equiv.Perm (X l))) (thresh : ℝ) :
    eigCount (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)) thresh ≤
    eigCount (URep.evalAlg_isHermitian (ρ.comap (torusBoxPermEquiv l).toMonoidHom)
      (openBoxLapAlg_symm (l + 3) (l + 3) (l + 3))) thresh :=
  eigCount_minimax _ _ (torus_lap_dominates_openBox l ρ) thresh

private lemma comap_mulEquiv_isIrred {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {ρ : URep G₂} (hirr : URep.IsIrred ρ) :
    URep.IsIrred (ρ.comap e.toMonoidHom) := by
  intro W hW
  exact hirr W fun g v hv => by
    have h1 := hW (e.symm g) v hv
    simpa [URep.actLin, URep.comap] using h1

/-- `(Ar4)` on the periodic 3D torus `X l`: for all `l` and `s ≥ 0`,
`torusD l s ≤ exp(C_ar4 * (1 + s)^(3/4) * log(2 + s))`. -/
theorem torusD_bound (l : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (torusD l s : ℝ) ≤ Real.exp (C_ar4 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
  have hside : ((boxSide (l + 3) (l + 3) (l + 3) : ℝ) ^ 2) = (R l) ^ 2 := by
    simp [boxSide, R]
  have hle_open : torusD l s ≤ openBoxD (l + 3) (l + 3) (l + 3) s := by
    let B := FerroPermCmp.BoxPt (l + 3) (l + 3) (l + 3)
    let toJ : Fin (URep.irrCount (Equiv.Perm (X l))) → Fin (URep.irrCount (Equiv.Perm B)) :=
      fun k => Classical.choose (URep.exists_equiv_irrRep
        (comap_mulEquiv_isIrred (torusBoxPermEquiv l) (URep.irrRep_isIrred (Equiv.Perm (X l)) k)))
    have htoJ_eqv : ∀ k,
        URep.EquivRep ((URep.irrRep (Equiv.Perm (X l)) k).comap (torusBoxPermEquiv l).toMonoidHom)
          (URep.irrRep (Equiv.Perm B) (toJ k)) :=
      fun k => Classical.choose_spec (URep.exists_equiv_irrRep
        (comap_mulEquiv_isIrred (torusBoxPermEquiv l) (URep.irrRep_isIrred (Equiv.Perm (X l)) k)))
    have htoJ_inj : Function.Injective toJ := by
      intro k₁ k₂ heq
      by_contra hne
      have h1 := htoJ_eqv k₁
      have h2 := htoJ_eqv k₂
      rw [heq] at h1
      obtain ⟨U, hU1, hU2, hUint⟩ := h1.trans h2.symm
      have heqv_X : URep.EquivRep (URep.irrRep (Equiv.Perm (X l)) k₁) (URep.irrRep (Equiv.Perm (X l)) k₂) :=
        ⟨U, hU1, hU2, fun g => by
          have := hUint ((torusBoxPermEquiv l).symm g)
          simpa [URep.comap] using this⟩
      exact URep.irrRep_distinct (Equiv.Perm (X l)) hne heqv_X
    unfold torusD openBoxD
    rw [hside]
    calc ∑ k : Fin (URep.irrCount (Equiv.Perm (X l))),
            eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k)
              (torusLapAlg_symm l)) (s / (R l) ^ 2)
        ≤ ∑ k : Fin (URep.irrCount (Equiv.Perm (X l))),
            eigCount (URep.evalAlg_isHermitian
              ((URep.irrRep (Equiv.Perm (X l)) k).comap (torusBoxPermEquiv l).toMonoidHom)
              (openBoxLapAlg_symm (l + 3) (l + 3) (l + 3))) (s / (R l) ^ 2) :=
          Finset.sum_le_sum fun k _ => torus_eigCount_le_openBox l _ _
      _ = ∑ k : Fin (URep.irrCount (Equiv.Perm (X l))),
            eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm B) (toJ k))
              (openBoxLapAlg_symm (l + 3) (l + 3) (l + 3))) (s / (R l) ^ 2) :=
          Finset.sum_congr rfl fun k _ =>
            eigCount_evalAlg_of_equiv (htoJ_eqv k) (openBoxLapAlg_symm (l + 3) (l + 3) (l + 3)) _
      _ = ∑ j ∈ Finset.univ.image toJ,
            eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm B) j)
              (openBoxLapAlg_symm (l + 3) (l + 3) (l + 3))) (s / (R l) ^ 2) :=
          (Finset.sum_image (f := fun j =>
            eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm B) j)
              (openBoxLapAlg_symm (l + 3) (l + 3) (l + 3))) (s / (R l) ^ 2))
            (fun a _ b _ h => htoJ_inj h)).symm
      _ ≤ ∑ j : Fin (URep.irrCount (Equiv.Perm B)),
            eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm B) j)
              (openBoxLapAlg_symm (l + 3) (l + 3) (l + 3))) (s / (R l) ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact (by exact_mod_cast hle_open : (torusD l s : ℝ) ≤ (openBoxD (l + 3) (l + 3) (l + 3) s : ℝ)).trans
    (openBoxD_bound (by omega) (by omega) (by omega) hs)

/-- Combined `(Fn2)` bound on the periodic torus `X l`: for any partition `P : X l → Fin q` (`q ≥ 1`)
and any irrep `ρ` of `Perm (X l)` with a torus eigenvalue `≤ s / R^2`,
`dim End_{partSubgroup P}(ρ) ≤ exp((20*q + 768*(log(2402*q) + 1)) * (1 + s)^(3/4) * log(2 + s))`. -/
theorem irrep_torus_lowEnergy_end_bound {l q : ℕ} (hq : 1 ≤ q)
    (P : X l → Fin q) {ρ : URep (Equiv.Perm (X l))} (hirr : URep.IsIrred ρ)
    {s : ℝ} (hs : 0 ≤ s)
    (hpos : 0 < eigCount (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)) (s / (R l) ^ 2)) :
    (Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) : ℝ) ≤
      Real.exp ((20 * (q : ℝ) + 768 * (Real.log (2402 * (q : ℝ)) + 1)) *
        (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
  let ρ' := ρ.comap (torusBoxPermEquiv l).toMonoidHom
  let P' : FerroPermCmp.BoxPt (l + 3) (l + 3) (l + 3) → Fin q := fun x => P (torusBoxEquiv l x)
  have hside : ((boxSide (l + 3) (l + 3) (l + 3) : ℝ) ^ 2) = (R l) ^ 2 := by simp [boxSide, R]
  have hpos' : 0 < eigCount (URep.evalAlg_isHermitian ρ' (openBoxLapAlg_symm (l + 3) (l + 3) (l + 3)))
      (s / ((boxSide (l + 3) (l + 3) (l + 3) : ℝ) ^ 2)) := by
    rw [hside]; exact lt_of_lt_of_le hpos (torus_eigCount_le_openBox l ρ _)
  have hfin : Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) ≤
      Module.finrank ℂ (URep.EndRep (ρ'.restrict (partSubgroup P'))) := by
    let incl : URep.EndRep (ρ.restrict (partSubgroup P)) →ₗ[ℂ]
        URep.EndRep (ρ'.restrict (partSubgroup P')) :=
      { toFun := fun T => ⟨T.1, fun σ => by
          have hmem : torusBoxPermEquiv l σ.1 ∈ partSubgroup P := fun y => by
            have h1 := σ.2 ((torusBoxEquiv l).symm y)
            simpa [P', torusBoxPermEquiv, Equiv.permCongr_apply] using h1
          exact T.2 ⟨torusBoxPermEquiv l σ.1, hmem⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.finrank_le_finrank_of_injective (f := incl) fun T₁ T₂ h => by
      have hval := congr_arg Subtype.val h
      exact Subtype.ext hval
  exact (by exact_mod_cast hfin : (Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) : ℝ) ≤ _).trans
    (irrep_openBox_lowEnergy_end_bound (by omega) (by omega) (by omega) hq P'
      (comap_mulEquiv_isIrred (torusBoxPermEquiv l) hirr) hs hpos')

/-- Torus low-energy `VPerm` membership: any irrep `ρ` of `Perm (X l)` with a torus eigenvalue
`≤ K / (12 * R^2)` has all matrix-entry real parts in `VPerm l K`. -/
theorem irrep_torus_lowEnergy_matEntry_mem_VPerm {l K : ℕ}
    {ρ : URep (Equiv.Perm (X l))} (hirr : URep.IsIrred ρ)
    (hpos : 0 < eigCount (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l))
      ((K : ℝ) / (12 * (R l) ^ 2)))
    (A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    (fun π : Equiv.Perm (X l) => (URep.matEntry ρ A π).re) ∈ VPerm l K := by
  let B := FerroPermCmp.BoxPt (l + 3) (l + 3) (l + 3)
  let ρ' := ρ.comap (torusBoxPermEquiv l).toMonoidHom
  have hN_eq : (l + 3) * (l + 3) * (l + 3) = V l := by unfold V; ring
  have hcardB : Fintype.card B = V l := by simp [B, FerroPermCmp.BoxPt, V]; ring
  have hside : ((boxSide (l + 3) (l + 3) (l + 3) : ℝ) ^ 2) = (R l) ^ 2 := by simp [boxSide, R]
  have hpos' : 0 < eigCount (URep.evalAlg_isHermitian ρ' (openBoxLapAlg_symm (l + 3) (l + 3) (l + 3)))
      (((K : ℝ) / 12) / ((boxSide (l + 3) (l + 3) (l + 3) : ℝ) ^ 2)) := by
    rw [hside, div_div]; exact lt_of_lt_of_le hpos (torus_eigCount_le_openBox l ρ _)
  obtain ⟨nu, Φ', hsum, hanti, hΦ'_orth, hΦ'_int, hΦ'_wt, hΦ'_top⟩ :=
    exists_irrep_topVec_embed (V_pos l) hcardB (comap_mulEquiv_isIrred (torusBoxPermEquiv l) hirr)
  obtain ⟨w, hw_ne, hw_top, hw_E⟩ :=
    irrep_lowEnergy_exists_real_topVec (V_pos l)
      (boxEdgeEnds (s0 := l + 3) (s1 := l + 3) (s2 := l + 3))
      Φ' hΦ'_orth hΦ'_int hΦ'_wt hΦ'_top hpos'
  have hgw : GoodWeight ((K : ℝ) / 12) (fun a : Fin ((l + 3) * (l + 3) * (l + 3)) => nu ⟨a.1, by omega⟩) := by
    have hcard_eq : Fintype.card B = (l + 3) * (l + 3) * (l + 3) := by simp [B, FerroPermCmp.BoxPt, mul_assoc]
    -- Transport `w` to `Word B ((l+3)*(l+3)*(l+3))` by `Fin.cast hN_eq.symm`
    let fc : Fin ((l + 3) * (l + 3) * (l + 3)) ≃ Fin (V l) := finCongr hN_eq
    let ew : FerroPermCmp.Word B ((l + 3) * (l + 3) * (l + 3)) ≃ FerroPermCmp.Word B (V l) :=
      { toFun := fun u x => fc (u x)
        invFun := fun u x => fc.symm (u x)
        left_inv := fun u => funext fun x => fc.symm_apply_apply _
        right_inv := fun u => funext fun x => fc.apply_symm_apply _ }
    let w' : FerroPermCmp.ESpace (FerroPermCmp.Word B ((l + 3) * (l + 3) * (l + 3))) :=
      FerroPermCmp.toE fun u => w.ofLp (ew u)
    have hcc : ∀ u : FerroPermCmp.Word B ((l + 3) * (l + 3) * (l + 3)),
        FerroPermCmp.colorCount u = (fun a => FerroPermCmp.colorCount (ew u) (fc a)) := fun u => by
      funext a; simp only [FerroPermCmp.colorCount, ew, Equiv.coe_fn_mk, fc.injective.eq_iff]
    have hw'_ne : w' ≠ 0 := by
      intro h0; apply hw_ne; ext u
      have hu := congr_arg (fun v : FerroPermCmp.ESpace _ => v.ofLp (ew.symm u)) h0
      simpa [w', FerroPermCmp.toE, ew.apply_symm_apply] using hu
    have hw'_top : FerroPermCmp.IsTopVec B ((l + 3) * (l + 3) * (l + 3)) w' (fun a => nu (fc a)) := by
      refine ⟨fun u hu => ?_, fun a b hab => ?_⟩
      · have hne_nu : FerroPermCmp.colorCount (ew u) ≠ nu := by
          intro heq; apply hu; rw [hcc u]; funext a; rw [heq]
        simpa [w', FerroPermCmp.toE] using hw_top.1 (ew u) hne_nu
      · ext u
        rw [FerroPermCmp.T_op_apply]
        have h0 := congr_arg (fun v : FerroPermCmp.ESpace _ => v.ofLp (ew u))
          (hw_top.2 (fc a) (fc b) (by simpa [fc] using hab))
        rw [FerroPermCmp.T_op_apply] at h0
        simp only [Pi.zero_apply] at h0
        change _ = (0 : ℝ)
        refine Eq.trans ?_ h0
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : u x = a ↔ ew u x = fc a := by simp [ew, fc.injective.eq_iff]
        by_cases hx : u x = a
        · simp only [hx, hiff.mp hx, ↓reduceIte, w', FerroPermCmp.toE, WithLp.ofLp_toLp]
          have hupd : ew (Function.update u x b) = Function.update (ew u) x (fc b) := by
            funext y; by_cases hy : y = x <;> simp [ew, hy]
          rw [hupd]
        · simp [hx, mt hiff.mpr hx]
    have hw'_norm : ‖w'‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv ew _ _ (fun _ => rfl)
    have hw'_E : (∑ e : BoxEdge (l + 3) (l + 3) (l + 3),
        FerroPermCmp.hForm (FerroPermCmp.wordAction B ((l + 3) * (l + 3) * (l + 3)))
          (boxEdgeEnds e).1 (boxEdgeEnds e).2 w'.ofLp) ≤
        (((K : ℝ) / 12) / ((boxSide (l + 3) (l + 3) (l + 3) : ℝ) ^ 2)) * ‖w'‖ ^ 2 := by
      rw [hw'_norm]
      refine le_trans ?_ hw_E
      refine Finset.sum_le_sum fun e _ => le_of_eq ?_
      unfold FerroPermCmp.hForm
      congr 1
      refine Fintype.sum_equiv ew _ _ fun u => ?_
      have hact : ew ((FerroPermCmp.wordAction B _).act (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2) u) =
          (FerroPermCmp.wordAction B (V l)).act (Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2) (ew u) := rfl
      simp only [w', FerroPermCmp.toE, WithLp.ofLp_toLp, hact]; rfl
    exact openBox_topVec_goodWeight (by omega) (by omega) (by omega) hw'_top hw'_ne
      (fun a b hab => hanti (by simpa [fc] using hab)) (by positivity) hw'_E
  have hdeg : V l - nu ⟨0, V_pos l⟩ ≤ K := by
    have h1 := hgw.2.2.1 (by positivity : 0 < (l + 3) * (l + 3) * (l + 3))
    have heq0 : (l + 3) * (l + 3) * (l + 3) - nu ⟨0, V_pos l⟩ = V l - nu ⟨0, V_pos l⟩ := by rw [hN_eq]
    rw [heq0] at h1
    have hle : ((V l - nu ⟨0, V_pos l⟩ : ℕ) : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast hle
  -- Transport `Φ'` from `wordRep B (V l)` to `wordRep (X l) (V l)` via `torusBoxEquiv l`
  let eB := wordEquiv B (V l) (V_pos l)
  let eX := wordEquiv (X l) (V l) (V_pos l)
  let eMid : FerroPermCmp.Word (X l) (V l) ≃ FerroPermCmp.Word B (V l) :=
    { toFun := fun w => w ∘ torusBoxEquiv l
      invFun := fun w => w ∘ (torusBoxEquiv l).symm
      left_inv := fun w => funext fun x => by simp
      right_inv := fun w => funext fun x => by simp }
  let wEquiv : Fin (wordRep (X l) (V l) (V_pos l)).dim ≃ Fin (wordRep B (V l) (V_pos l)).dim :=
    (eX.trans eMid).trans eB.symm
  let Φ : Matrix (Fin (wordRep (X l) (V l) (V_pos l)).dim) (Fin ρ.dim) ℂ :=
    Matrix.of fun i c => Φ' (wEquiv i) c
  have hΦ_orth : Φᴴ * Φ = 1 := by
    ext c₁ c₂
    simp only [Φ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Fintype.sum_equiv wEquiv _ (fun k => star (Φ' k c₁) * Φ' k c₂) (fun _ => rfl)]
    have h1 := congrArg (fun M : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ => M c₁ c₂) hΦ'_orth
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
  have hΦ_int : ∀ σ : Equiv.Perm (X l),
      (wordRep (X l) (V l) (V_pos l)).mat σ * Φ = Φ * ρ.mat σ := by
    intro σ
    ext i c
    let σ' : Equiv.Perm B := (torusBoxPermEquiv l).symm σ
    have h1 := congrArg (fun M => M (wEquiv i) c) (hΦ'_int σ')
    have hR : (Φ * ρ.mat σ) i c = (Φ' * ρ'.mat σ') (wEquiv i) c := by
      simp only [Φ, ρ', URep.comap, Matrix.mul_apply, Matrix.of_apply, σ',
        MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    rw [hR, ← h1]
    simp only [Matrix.mul_apply, Φ, Matrix.of_apply]
    rw [Fintype.sum_equiv wEquiv _ (fun k =>
      (wordRep B (V l) (V_pos l)).mat σ' (wEquiv i) k * Φ' k c) fun j => ?_]
    congr 1
    rw [wordRep_mat_apply, wordRep_mat_apply]
    have hiff : eX j = eX i ∘ ⇑σ ↔ eB (wEquiv j) = eB (wEquiv i) ∘ ⇑σ' := by
      simp only [wEquiv, eMid, Equiv.trans_apply, Equiv.coe_fn_mk, eB.apply_symm_apply, σ',
        torusBoxPermEquiv]
      constructor
      · intro h; funext x
        have hx := congr_fun h (torusBoxEquiv l x)
        simp only [Function.comp_apply, MulEquiv.symm_mk, MulEquiv.coe_mk, Equiv.permCongr_symm,
          Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hx ⊢
        exact hx
      · intro h; funext y
        have hy := congr_fun h ((torusBoxEquiv l).symm y)
        simp only [Function.comp_apply, MulEquiv.symm_mk, MulEquiv.coe_mk, Equiv.permCongr_symm,
          Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hy ⊢
        exact hy
    change (if eX j = eX i ∘ ⇑σ then (1 : ℂ) else 0) =
      if eB (wEquiv j) = eB (wEquiv i) ∘ ⇑σ' then (1 : ℂ) else 0
    rw [if_congr hiff rfl rfl]
  have hΦ_wt : ∀ (i : Fin (wordRep (X l) (V l) (V_pos l)).dim) (c : Fin ρ.dim),
      FerroPermCmp.colorCount (eX i) ≠ nu → Φ i c = 0 := by
    intro i c hne
    simp only [Φ, Matrix.of_apply]
    refine hΦ'_wt (wEquiv i) c ?_
    have hcc : FerroPermCmp.colorCount (eB (wEquiv i)) = FerroPermCmp.colorCount (eX i) := by
      funext a
      simp only [wEquiv, eMid, Equiv.trans_apply, Equiv.coe_fn_mk, eB.apply_symm_apply,
        FerroPermCmp.colorCount]
      refine Finset.card_bij (fun x _ => torusBoxEquiv l x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx ⊢; exact hx
      · intro x₁ _ x₂ _ h; exact (torusBoxEquiv l).injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨(torusBoxEquiv l).symm y,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Function.comp_apply, (torusBoxEquiv l).apply_symm_apply, hy]⟩,
          (torusBoxEquiv l).apply_symm_apply y⟩
    rwa [hcc]
  exact irrep_matEntry_re_mem_VPerm Φ hΦ_orth hΦ_int hΦ_wt hdeg A

end FerroBridge
