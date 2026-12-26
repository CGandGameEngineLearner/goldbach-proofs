import Mathlib
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroAux
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroSubspace

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess

open scoped Matrix BigOperators
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix

/-! ### Real weighted filtrations `RFil` and Kempf-Ness semistable tensor product -/

section KempfNess

/-- A weighted filtration on `n → ℝ` given by a basis and monotone weights. -/
structure RFil (n : Type 0) [Fintype n] [DecidableEq n] where
  basis : Module.Basis (Fin (Fintype.card n)) ℝ (n → ℝ)
  wt : Fin (Fintype.card n) → ℝ
  mono : Monotone wt

namespace RFil

variable {n m : Type 0} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Subspace of the filtration at threshold `t`: span of basis vectors with weight `≥ t`. -/
def sub (F : RFil n) (t : ℝ) : Submodule ℝ (n → ℝ) :=
  Submodule.span ℝ {v : n → ℝ | ∃ k, t ≤ F.wt k ∧ F.basis k = v}

lemma sub_antitone (F : RFil n) : Antitone F.sub := by
  intro s t hst
  exact Submodule.span_mono fun _ ⟨k, hk, h⟩ => ⟨k, hst.trans hk, h⟩

lemma sub_top_of_le (F : RFil n) {t : ℝ} (ht : ∀ k, t ≤ F.wt k) : F.sub t = ⊤ := by
  unfold sub
  have hset : {v : n → ℝ | ∃ k, t ≤ F.wt k ∧ F.basis k = v} = Set.range F.basis := by
    ext v; simp only [Set.mem_setOf_eq, Set.mem_range]
    exact ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, ht k, h⟩⟩
  rw [hset, F.basis.span_eq]

lemma sub_bot_of_gt (F : RFil n) {t : ℝ} (ht : ∀ k, F.wt k < t) : F.sub t = ⊥ := by
  unfold sub
  have hset : {v : n → ℝ | ∃ k, t ≤ F.wt k ∧ F.basis k = v} = ∅ := by
    ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, hk, _⟩; linarith [ht k]
  rw [hset, Submodule.span_empty]

/-- Degree of a subspace `U` with respect to `F`. -/
def deg (F : RFil n) (U : Submodule ℝ (n → ℝ)) : ℝ :=
  if hne : 0 < Fintype.card n then
    F.wt ⟨0, hne⟩ * (Module.finrank ℝ U : ℝ) +
      ∑ k : Fin (Fintype.card n - 1),
        (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
          (Module.finrank ℝ ((U ⊓ F.sub (F.wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (n → ℝ))) : ℝ)
  else 0

lemma deg_bot (F : RFil n) : F.deg ⊥ = 0 := by
  unfold deg
  split_ifs with hne
  · have h0 : ∀ X : Submodule ℝ (n → ℝ),
        Module.finrank ℝ ((⊥ ⊓ X : Submodule ℝ (n → ℝ))) = 0 := fun X => by
      rw [bot_inf_eq]; exact finrank_bot ℝ (n → ℝ)
    simp [finrank_bot, h0]
  · rfl

/-- When `U = span {F.basis k | k ∈ S}`, `F.deg U = ∑ k ∈ S, F.wt k`. -/
lemma deg_span_basis (F : RFil n) (S : Finset (Fin (Fintype.card n))) :
    F.deg (Submodule.span ℝ (F.basis '' (S : Set (Fin (Fintype.card n))))) = ∑ k ∈ S, F.wt k := by
  let N := Fintype.card n
  unfold deg
  split_ifs with hne
  · -- For any t, finrank (span S ⊓ F.sub t) = (S.filter (fun k => t ≤ F.wt k)).card
    have hinf_dim : ∀ t : ℝ,
        Module.finrank ℝ ((Submodule.span ℝ (F.basis '' (S : Set (Fin N))) ⊓ F.sub t : Submodule ℝ (n → ℝ))) =
        (S.filter (fun k => t ≤ F.wt k)).card := by
      intro t
      let T : Finset (Fin N) := Finset.univ.filter (fun k => t ≤ F.wt k)
      have hsub_eq : F.sub t = Submodule.span ℝ (F.basis '' (T : Set (Fin N))) := by
        unfold sub; congr 1; ext v
        simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, T]
      rw [hsub_eq]
      have hsupp : ∀ (A : Finset (Fin N)) (v : n → ℝ),
          v ∈ Submodule.span ℝ (F.basis '' (A : Set (Fin N))) →
          ∀ k, k ∉ A → F.basis.repr v k = 0 := by
        intro A v hv
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy k hk => by simp [hx k hk, hy k hk])
          (fun c x _ hx k hk => by simp [hx k hk]) hv
        rintro _ ⟨a, ha, rfl⟩ k hk
        rw [F.basis.repr_self, Finsupp.single_apply]
        split_ifs with h
        · subst h; exact (hk ha).elim
        · rfl
      have hinf_eq : Submodule.span ℝ (F.basis '' (S : Set (Fin N))) ⊓
          Submodule.span ℝ (F.basis '' (T : Set (Fin N))) =
          Submodule.span ℝ (F.basis '' ((S ∩ T : Finset (Fin N)) : Set (Fin N))) := by
        apply le_antisymm
        · intro v ⟨hvS, hvT⟩
          have hv_eq : v = ∑ k ∈ S ∩ T, F.basis.repr v k • F.basis k := by
            conv_lhs => rw [← F.basis.sum_repr v]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
            rw [Finset.mem_inter, not_and_or] at hk
            rcases hk with hS | hT
            · rw [hsupp S v hvS k hS, zero_smul]
            · rw [hsupp T v hvT k hT, zero_smul]
          rw [hv_eq]
          exact Submodule.sum_mem _ fun k hk =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
        · exact le_inf
            (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
            (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
      rw [hinf_eq]
      have hfin := finrank_span_eq_card (F.basis.linearIndependent.comp
        (Subtype.val : (S ∩ T : Finset (Fin N)) → Fin N) Subtype.val_injective)
      have hrange : Set.range (F.basis ∘ (Subtype.val : (S ∩ T : Finset (Fin N)) → Fin N)) =
          F.basis '' ((S ∩ T : Finset (Fin N)) : Set (Fin N)) := by
        ext v
        simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Finset.mem_coe, Subtype.exists]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      rw [hrange] at hfin
      rw [hfin, Fintype.card_coe]
      congr 1; ext k; simp [T]
    have hS_dim : Module.finrank ℝ (Submodule.span ℝ (F.basis '' (S : Set (Fin N)))) = S.card := by
      have := hinf_dim (F.wt ⟨0, hne⟩)
      rw [F.sub_top_of_le (fun k => F.mono (Fin.le_def.mpr (Nat.zero_le _))), inf_top_eq] at this
      have hfilt : S.filter (fun k => F.wt ⟨0, hne⟩ ≤ F.wt k) = S :=
        Finset.filter_true_of_mem fun k _ => F.mono (Fin.le_def.mpr (Nat.zero_le _))
      rwa [hfilt] at this
    rw [hS_dim]
    simp_rw [hinf_dim]
    -- Rewrite each card as ∑ k ∈ S, if ... then 1 else 0 and exchange sums
    have h1 : (S.card : ℝ) = ∑ _k ∈ S, (1 : ℝ) := by simp
    have h2 : ∀ a : Fin (N - 1),
        ((S.filter (fun k => F.wt ⟨a.1 + 1, by omega⟩ ≤ F.wt k)).card : ℝ) =
        ∑ k ∈ S, if F.wt ⟨a.1 + 1, by omega⟩ ≤ F.wt k then (1 : ℝ) else 0 := by
      intro a; simp [Finset.sum_ite]
    rw [h1, Finset.mul_sum]
    simp_rw [h2, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    -- Show F.wt 0 + ∑ a, (if F.wt (a+1) ≤ F.wt k then F.wt (a+1) - F.wt a else 0) = F.wt k
    have htel : ∀ m : ℕ, (hm : m < N) →
        F.wt ⟨0, hne⟩ + ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m),
          (F.wt ⟨a.1 + 1, by omega⟩ - F.wt ⟨a.1, by omega⟩) = F.wt ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro hm; simp
      | succ m ih =>
        intro hm
        have hm' : m < N := Nat.lt_of_succ_lt hm
        have hf : Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨m, by omega⟩ : Fin (N - 1)) ∉ Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m) := by simp
        rw [hf, Finset.sum_insert hnot]
        linarith [ih hm']
    -- Notice: if F.wt (a+1) ≤ F.wt k and a.1 ≥ k.1, then F.wt (a+1) = F.wt k = F.wt a so diff = 0!
    -- And if a.1 < k.1, then F.wt (a+1) ≤ F.wt k always holds by mono!
    have hsum_eq : ∑ a : Fin (N - 1),
        (F.wt ⟨a.1 + 1, by omega⟩ - F.wt ⟨a.1, by omega⟩) *
          (if F.wt ⟨a.1 + 1, by omega⟩ ≤ F.wt k then (1 : ℝ) else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) => a.1 < k.1),
          (F.wt ⟨a.1 + 1, by omega⟩ - F.wt ⟨a.1, by omega⟩) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hak : a.1 < k.1
      · have hle : F.wt ⟨a.1 + 1, by omega⟩ ≤ F.wt k := F.mono (Fin.le_def.mpr (show a.1 + 1 ≤ k.1 by omega))
        simp [hak, hle]
      · simp only [hak, ite_false]
        by_cases hle : F.wt ⟨a.1 + 1, by omega⟩ ≤ F.wt k
        · have hge1 : F.wt k ≤ F.wt ⟨a.1, by omega⟩ := F.mono (Fin.le_def.mpr (show k.1 ≤ a.1 by omega))
          have hge2 : F.wt ⟨a.1, by omega⟩ ≤ F.wt ⟨a.1 + 1, by omega⟩ := F.mono (Fin.le_def.mpr (Nat.le_succ a.1))
          have heq : F.wt ⟨a.1 + 1, by omega⟩ = F.wt ⟨a.1, by omega⟩ := by linarith
          simp [heq]
        · simp [hle]
    rw [mul_one, hsum_eq, htel k.1 k.2]
  · have h0 : Fintype.card n = 0 := Nat.eq_zero_of_not_pos hne
    have hE : IsEmpty (Fin (Fintype.card n)) := by rw [h0]; infer_instance
    rw [Finset.eq_empty_of_isEmpty S]
    simp

lemma deg_top (F : RFil n) : F.deg ⊤ = ∑ k : Fin (Fintype.card n), F.wt k := by
  have htop : (⊤ : Submodule ℝ (n → ℝ)) =
      Submodule.span ℝ (F.basis '' ((Finset.univ : Finset (Fin (Fintype.card n))) : Set (Fin (Fintype.card n)))) := by
    simp [F.basis.span_eq]
  rw [htop]
  exact F.deg_span_basis Finset.univ

/-- Kempf-Ness potential `Φ_F(H)` for a single weighted filtration `F`. -/
def phi (F : RFil n) (H : Matrix n n ℝ) : ℝ :=
  if hne : 0 < Fintype.card n then
    F.wt ⟨0, hne⟩ * Real.log H.det +
      ∑ k : Fin (Fintype.card n - 1),
        (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
          logGramDet H (F.sub (F.wt ⟨k.1 + 1, by omega⟩))
  else 0

/-- Kempf-Ness gradient `G_F(H)` for a single weighted filtration `F`. -/
def grad (F : RFil n) {H : Matrix n n ℝ} (hH : H.PosDef) : Matrix n n ℝ :=
  if hne : 0 < Fintype.card n then
    F.wt ⟨0, hne⟩ • (1 : Matrix n n ℝ) +
      ∑ k : Fin (Fintype.card n - 1),
        (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) •
          orthProj hH (F.sub (F.wt ⟨k.1 + 1, by omega⟩))
  else 0

lemma phi_one (F : RFil n) : F.phi 1 = 0 := by
  unfold phi
  split_ifs <;> simp [logGramDet_one]

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_smul_real {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  change (c • A)ᴴ = c • A
  rw [Matrix.conjTranspose_smul, star_trivial, hA]

lemma grad_isHermitian (F : RFil n) {H : Matrix n n ℝ} (hH : H.PosDef) :
    (F.grad hH).IsHermitian := by
  unfold grad
  split_ifs with hne
  · refine (isHermitian_smul_real Matrix.isHermitian_one _).add ?_
    have hsum : ∀ (s : Finset (Fin (Fintype.card n - 1))),
        (∑ k ∈ s, (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) •
          orthProj hH (F.sub (F.wt ⟨k.1 + 1, by omega⟩))).IsHermitian := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [Matrix.isHermitian_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (isHermitian_smul_real (orthProj_isHermitian hH _) _).add ih
    exact hsum Finset.univ
  · exact Matrix.isHermitian_zero

lemma grad_trace (F : RFil n) {H : Matrix n n ℝ} (hH : H.PosDef) :
    (F.grad hH).trace = F.deg ⊤ := by
  unfold grad deg
  split_ifs with hne
  · have htop_inf : ∀ X : Submodule ℝ (n → ℝ),
        Module.finrank ℝ ((⊤ ⊓ X : Submodule ℝ (n → ℝ))) = Module.finrank ℝ X := fun X => by
      rw [top_inf_eq]
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_sum,
      smul_eq_mul, orthProj_trace, htop_inf, finrank_top, Module.finrank_pi]
  · exact Matrix.trace_zero n ℝ

lemma hasDerivAt_phi_symExp (F : RFil n) {H Y : Matrix n n ℝ} (hH : H.PosDef)
    (hY : Y.IsHermitian) :
    HasDerivAt (fun t => F.phi (posDefSqrt hH * symExp hY t * posDefSqrt hH))
      (Y * F.grad hH).trace 0 := by
  unfold phi grad
  split_ifs with hne
  · have hdet_fun : ∀ t : ℝ, Real.log (posDefSqrt hH * symExp hY t * posDefSqrt hH).det =
        Real.log H.det + t * Y.trace := by
      intro t
      rw [Matrix.det_mul, Matrix.det_mul, symExp_det]
      have hsq : (posDefSqrt hH).det * (posDefSqrt hH).det = H.det := by
        rw [← Matrix.det_mul, posDefSqrt_mul_self]
      have hdet_eq : (posDefSqrt hH).det * Real.exp (t * Y.trace) * (posDefSqrt hH).det =
          H.det * Real.exp (t * Y.trace) := by rw [← hsq]; ring
      rw [hdet_eq, Real.log_mul hH.det_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hd0 : HasDerivAt (fun t => F.wt ⟨0, hne⟩ * Real.log (posDefSqrt hH * symExp hY t * posDefSqrt hH).det)
        (F.wt ⟨0, hne⟩ * Y.trace) 0 := by
      simp_rw [hdet_fun]
      have h1 : HasDerivAt (fun t : ℝ => Real.log H.det + t * Y.trace) Y.trace 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const Y.trace).const_add (Real.log H.det)
      exact h1.const_mul _
    have hds := HasDerivAt.fun_sum (u := Finset.univ) fun k : Fin (Fintype.card n - 1) => fun _ =>
      (hasDerivAt_logGramDet_symExp hH hY (F.sub (F.wt ⟨k.1 + 1, by omega⟩))).const_mul
        (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩)
    convert hd0.add hds using 1
    simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)

lemma convexOn_phi_symExp (F : RFil n) {H Y : Matrix n n ℝ} (hH : H.PosDef) (hY : Y.IsHermitian) :
    ConvexOn ℝ Set.univ (fun t => F.phi (posDefSqrt hH * symExp hY t * posDefSqrt hH)) := by
  unfold phi
  split_ifs with hne
  · have haff : ∀ a b : ℝ, ConvexOn ℝ Set.univ (fun t : ℝ => a + b * t) := fun a b =>
      ⟨convex_univ, fun x _ y _ p q _ _ hpq => by
        simp only [smul_eq_mul]
        have : a + b * (p * x + q * y) = p * (a + b * x) + q * (a + b * y) := by
          linear_combination -a * hpq
        exact this.le⟩
    have hdet_conv : ConvexOn ℝ Set.univ
        (fun t => F.wt ⟨0, hne⟩ * Real.log (posDefSqrt hH * symExp hY t * posDefSqrt hH).det) := by
      have hfun : (fun t => F.wt ⟨0, hne⟩ * Real.log (posDefSqrt hH * symExp hY t * posDefSqrt hH).det) =
          fun t => F.wt ⟨0, hne⟩ * Real.log H.det + (F.wt ⟨0, hne⟩ * Y.trace) * t := by
        funext t
        rw [Matrix.det_mul, Matrix.det_mul, symExp_det]
        have hsq : (posDefSqrt hH).det * (posDefSqrt hH).det = H.det := by
          rw [← Matrix.det_mul, posDefSqrt_mul_self]
        have hdet_eq : (posDefSqrt hH).det * Real.exp (t * Y.trace) * (posDefSqrt hH).det =
            H.det * Real.exp (t * Y.trace) := by rw [← hsq]; ring
        rw [hdet_eq, Real.log_mul hH.det_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      rw [hfun]
      exact haff _ _
    have hsum_conv : ∀ s : Finset (Fin (Fintype.card n - 1)),
        ConvexOn ℝ Set.univ (fun t => ∑ k ∈ s,
          (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
            logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH)
              (F.sub (F.wt ⟨k.1 + 1, by omega⟩))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | insert a s ha ih =>
        have hfun : (fun t => ∑ k ∈ insert a s,
            (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
              logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH)
                (F.sub (F.wt ⟨k.1 + 1, by omega⟩))) =
            (fun t => (F.wt ⟨a.1 + 1, by omega⟩ - F.wt ⟨a.1, by omega⟩) *
              logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH)
                (F.sub (F.wt ⟨a.1 + 1, by omega⟩))) +
            (fun t => ∑ k ∈ s,
              (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
                logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH)
                  (F.sub (F.wt ⟨k.1 + 1, by omega⟩))) := by
          funext t; exact Finset.sum_insert ha
        rw [hfun]
        have hdiff_nn : 0 ≤ F.wt ⟨a.1 + 1, by omega⟩ - F.wt ⟨a.1, by omega⟩ :=
          sub_nonneg.mpr (F.mono (Fin.le_def.mpr (Nat.le_succ a.1)))
        exact ((convexOn_logGramDet_symExp hH hY _).smul hdiff_nn).add ih
    exact hdet_conv.add (hsum_conv Finset.univ)
  · exact convexOn_const 0 convex_univ

/-- Recession slope of `t ↦ F.phi (H^{1/2} e^{t Y} H^{1/2}) / t` in terms of `F.deg` on pulled-back lower eigenspaces. -/
lemma tendsto_phi_div (F : RFil n) {H Y : Matrix n n ℝ} (hH : H.PosDef) (hY : Y.IsHermitian) :
    let σ := eigSort hY
    let ev := fun a : Fin (Fintype.card n) => hY.eigenvalues (σ a)
    let E' : Fin (Fintype.card n) → Submodule ℝ (n → ℝ) :=
      fun a => (lowerEigenspace hY (ev a)).map (posDefInvSqrt hH).mulVecLin
    Filter.Tendsto
      (fun t => F.phi (posDefSqrt hH * symExp hY t * posDefSqrt hH) / t)
      Filter.atTop
      (nhds (if hne : 0 < Fintype.card n then
        ev ⟨Fintype.card n - 1, Nat.sub_lt hne zero_lt_one⟩ * F.deg ⊤ -
          ∑ a : Fin (Fintype.card n - 1),
            (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) * F.deg (E' ⟨a.1, by omega⟩)
        else 0)) := by
  intro σ ev E'
  by_cases hne : 0 < Fintype.card n
  · rw [dif_pos hne]
    let N := Fintype.card n
    -- Step 1: Limit of F.wt 0 * log det(H(t)) / t = F.wt 0 * Y.trace
    have hdet_lim : Filter.Tendsto
        (fun t => (F.wt ⟨0, hne⟩ * Real.log (posDefSqrt hH * symExp hY t * posDefSqrt hH).det) / t)
        Filter.atTop (nhds (F.wt ⟨0, hne⟩ * Y.trace)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => F.wt ⟨0, hne⟩ * Y.trace + F.wt ⟨0, hne⟩ * Real.log H.det / t)
          Filter.atTop (nhds (F.wt ⟨0, hne⟩ * Y.trace + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Matrix.det_mul, Matrix.det_mul, symExp_det]
      have hsq : (posDefSqrt hH).det * (posDefSqrt hH).det = H.det := by
        rw [← Matrix.det_mul, posDefSqrt_mul_self]
      have hdet_eq : (posDefSqrt hH).det * Real.exp (t * Y.trace) * (posDefSqrt hH).det =
          H.det * Real.exp (t * Y.trace) := by rw [← hsq]; ring
      rw [hdet_eq, Real.log_mul hH.det_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      field_simp [ht.ne']
      ring
    -- Step 2: Y.trace = ev (N-1) * N - ∑ a, (ev (a+1) - ev a) * dim(E' a)
    have hE'_dim : ∀ a : Fin N, Module.finrank ℝ (E' a) = Module.finrank ℝ (lowerEigenspace hY (ev a)) := by
      intro a
      have hinj : Function.Injective (posDefInvSqrt hH).mulVecLin := by
        intro x y hxy
        have := congrArg (posDefSqrt hH).mulVec hxy
        simpa [Matrix.mulVec_mulVec, posDefSqrt_mul_invSqrt] using this
      exact (Submodule.equivMapOfInjective (posDefInvSqrt hH).mulVecLin hinj _).finrank_eq.symm
    have hE_inf_dim : ∀ (W : Submodule ℝ (n → ℝ)) (a : Fin N),
        Module.finrank ℝ ((W.map (posDefSqrt hH).mulVecLin ⊓ lowerEigenspace hY (ev a) : Submodule ℝ (n → ℝ))) =
        Module.finrank ℝ ((E' a ⊓ W : Submodule ℝ (n → ℝ))) := by
      intro W a
      have hinj : Function.Injective (posDefInvSqrt hH).mulVecLin := by
        intro x y hxy
        have := congrArg (posDefSqrt hH).mulVec hxy
        simpa [Matrix.mulVec_mulVec, posDefSqrt_mul_invSqrt] using this
      have hsub : Submodule.map (posDefInvSqrt hH).mulVecLin
          (W.map (posDefSqrt hH).mulVecLin ⊓ lowerEigenspace hY (ev a)) = E' a ⊓ W := by
        ext v
        simp only [Submodule.mem_map, Submodule.mem_inf, E']
        constructor
        · rintro ⟨w, ⟨⟨u, hu, rfl⟩, hwE⟩, rfl⟩
          refine ⟨⟨_, hwE, rfl⟩, ?_⟩
          simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using hu
        · rintro ⟨⟨w, hwE, rfl⟩, hvW⟩
          refine ⟨w, ⟨⟨(posDefInvSqrt hH).mulVec w, hvW, ?_⟩, hwE⟩, rfl⟩
          simp [Matrix.mulVec_mulVec, posDefSqrt_mul_invSqrt]
      rw [(Submodule.equivMapOfInjective (posDefInvSqrt hH).mulVecLin hinj _).finrank_eq, hsub]
    -- Also Y.trace = ∑ a, ev a = ev(N-1)*N - ∑ a, (ev(a+1) - ev a) * dim(lowerEigenspace hY (ev a))
    have htr_id : Y.trace =
        ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * (N : ℝ) -
          ∑ a : Fin (N - 1),
            (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
              (Module.finrank ℝ (E' ⟨a.1, by omega⟩) : ℝ) := by
      -- Apply tendsto_logGramDet_div to W = ⊤!
      have ht_top := tendsto_logGramDet_div hH hY ⊤
      dsimp only at ht_top
      rw [dif_pos hne] at ht_top
      have ht_top2 : Filter.Tendsto
          (fun t => logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH) ⊤ / t)
          Filter.atTop (nhds Y.trace) := by
        have h1 : Filter.Tendsto (fun t : ℝ => Y.trace + Real.log H.det / t)
            Filter.atTop (nhds (Y.trace + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        have hHt : (posDefSqrt hH * symExp hY t * posDefSqrt hH).PosDef := by
          have hinj : Function.Injective (posDefSqrt hH).mulVec := by
            intro x y hxy
            have := congrArg (posDefInvSqrt hH).mulVec hxy
            simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using this
          have hsh : (posDefSqrt hH)ᴴ = posDefSqrt hH := posDefSqrt_isHermitian hH
          have hpd := (symExp_posDef hY t).conjTranspose_mul_mul_same hinj
          rw [hsh] at hpd
          exact hpd
        rw [logGramDet_top hHt, Matrix.det_mul, Matrix.det_mul, symExp_det]
        have hsq : (posDefSqrt hH).det * (posDefSqrt hH).det = H.det := by
          rw [← Matrix.det_mul, posDefSqrt_mul_self]
        have hdet_eq : (posDefSqrt hH).det * Real.exp (t * Y.trace) * (posDefSqrt hH).det =
            H.det * Real.exp (t * Y.trace) := by rw [← hsq]; ring
        rw [hdet_eq, Real.log_mul hH.det_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        field_simp [ht.ne']
        ring
      have heq := tendsto_nhds_unique ht_top2 ht_top
      rw [heq]
      have hinf_top : ∀ X : Submodule ℝ (n → ℝ),
          Module.finrank ℝ ((X ⊓ ⊤ : Submodule ℝ (n → ℝ))) = Module.finrank ℝ X := fun X => by
        rw [inf_top_eq]
      rw [finrank_top, Module.finrank_pi]
      refine congrArg (fun x => ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * (N : ℝ) - x) ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      have hdim := hE_inf_dim ⊤ ⟨a.1, by omega⟩
      dsimp only [ev, σ] at hdim
      rw [hdim, hinf_top]
    -- Step 3: Combine limits for all k in Fin (N-1)
    have hsum_tendsto : ∀ (s : Finset (Fin (N - 1))) (f : Fin (N - 1) → ℝ → ℝ) (L : Fin (N - 1) → ℝ),
        (∀ k ∈ s, Filter.Tendsto (f k) Filter.atTop (nhds (L k))) →
        Filter.Tendsto (fun t => ∑ k ∈ s, f k t) Filter.atTop (nhds (∑ k ∈ s, L k)) := by
      intro s f L h
      classical
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | insert a s ha ih =>
        have hfun : (fun t => ∑ k ∈ insert a s, f k t) = fun t => f a t + ∑ k ∈ s, f k t := by
          funext t; exact Finset.sum_insert ha
        rw [hfun, Finset.sum_insert ha]
        exact (h a (Finset.mem_insert_self a s)).add
          (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    have hsum_lim : Filter.Tendsto
        (fun t => ∑ k : Fin (N - 1),
          (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
            (logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH)
              (F.sub (F.wt ⟨k.1 + 1, by omega⟩)) / t))
        Filter.atTop
        (nhds (∑ k : Fin (N - 1),
          (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
            (ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ *
                (Module.finrank ℝ (F.sub (F.wt ⟨k.1 + 1, by omega⟩)) : ℝ) -
              ∑ a : Fin (N - 1),
                (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
                  (Module.finrank ℝ ((E' ⟨a.1, by omega⟩ ⊓ F.sub (F.wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (n → ℝ))) : ℝ)))) := by
      refine hsum_tendsto Finset.univ _ _ fun k _ => ?_
      have hk := tendsto_logGramDet_div hH hY (F.sub (F.wt ⟨k.1 + 1, by omega⟩))
      dsimp only at hk
      rw [dif_pos hne] at hk
      have hdim_k : ∀ a : Fin (N - 1),
          Module.finrank ℝ ((Submodule.map (posDefSqrt hH).mulVecLin (F.sub (F.wt ⟨k.1 + 1, by omega⟩)) ⊓
            lowerEigenspace hY (hY.eigenvalues (eigSort hY ⟨a.1, by omega⟩)) : Submodule ℝ (n → ℝ))) =
          Module.finrank ℝ ((E' ⟨a.1, by omega⟩ ⊓ F.sub (F.wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (n → ℝ))) := fun a =>
        hE_inf_dim (F.sub (F.wt ⟨k.1 + 1, by omega⟩)) ⟨a.1, by omega⟩
      simp_rw [hdim_k] at hk
      exact hk.const_mul _
    have htot := hdet_lim.add hsum_lim
    have hfun_eq : (fun t => F.phi (posDefSqrt hH * symExp hY t * posDefSqrt hH) / t) =
        fun t => (F.wt ⟨0, hne⟩ * Real.log (posDefSqrt hH * symExp hY t * posDefSqrt hH).det) / t +
          ∑ k : Fin (N - 1), (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
            (logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH)
              (F.sub (F.wt ⟨k.1 + 1, by omega⟩)) / t) := by
      funext t
      unfold phi
      rw [dif_pos hne, add_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfun_eq]
    convert htot using 2; dsimp only [N]
    -- Algebraic rearrangement of the limit!
    rw [htr_id]
    unfold deg
    have htop_inf : ∀ X : Submodule ℝ (n → ℝ),
        Module.finrank ℝ ((⊤ ⊓ X : Submodule ℝ (n → ℝ))) = Module.finrank ℝ X := fun X => by
      rw [top_inf_eq]
    simp only [dif_pos hne, finrank_top, Module.finrank_pi, htop_inf]
    simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k a : Fin (N - 1) =>
        (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
          ((ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
            (Module.finrank ℝ ((E' ⟨a.1, by omega⟩ ⊓ F.sub (F.wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (n → ℝ))) : ℝ)))]
    have hS1 : ∑ k : Fin (N - 1), ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ *
        ((F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
          (Module.finrank ℝ (F.sub (F.wt ⟨k.1 + 1, by omega⟩)) : ℝ)) =
        ∑ k : Fin (N - 1), (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
          (ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ *
            (Module.finrank ℝ (F.sub (F.wt ⟨k.1 + 1, by omega⟩)) : ℝ)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hS2 : ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
        (F.wt ⟨0, hne⟩ * (Module.finrank ℝ (E' ⟨a.1, by omega⟩) : ℝ)) =
        ∑ a : Fin (N - 1), F.wt ⟨0, hne⟩ * ((ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
          (Module.finrank ℝ (E' ⟨a.1, by omega⟩) : ℝ)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hS3 : ∑ a : Fin (N - 1), ∑ k : Fin (N - 1),
        (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
          ((F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
            (Module.finrank ℝ ((E' ⟨a.1, by omega⟩ ⊓ F.sub (F.wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (n → ℝ))) : ℝ)) =
        ∑ a : Fin (N - 1), ∑ k : Fin (N - 1),
          (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
            ((ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
              (Module.finrank ℝ ((E' ⟨a.1, by omega⟩ ⊓ F.sub (F.wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (n → ℝ))) : ℝ)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hS1, hS2, hS3]
    ring
  · rw [dif_neg hne]
    simp [phi, dif_neg hne]


end RFil

end KempfNess

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess
