-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.TorusMatrixReduction.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 96f07a04c4d931644f0a636ceb7efcd563f8c7205b3a0fef9e338bf279f05205.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle
import Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.TorusWeilTrace
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalAndReduction
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PicardAndSUnits
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ReciprocityBridge
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1NormAndReciprocity
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PrimeLocal
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1Descent

/-!
Torus matrix reduction, adelic embedding `T(A_F) ↪ (A_{L₀}ˣ)^r`, character extension,
and two-place Chebotarev patching for `V4AdelicTorusCharacterWeilTraces`:
1. `inner_torus_eq_quasisplit`: when `D = ∅`, `eqs g ↔ ∃ t, g.val = T w t` over every
   char-`p` field `R`, every `d g` and `j v` is diagonal, so `H v` and `rat` coincide
   with the untwisted quasi-split torus (`d = 1`, `j = 1`).
2. `localEmbed_placeAbove_range_eq`: valuation-order compatibility, closedness of range
   `= closure (incV V '' L₀)`, and continuous inverse for `ι_w : w.localField →+* Ev V`.
3. `torus_char_extend_to_splitting_field`: embeds `A' ↪ (Fin r → A_{L₀}ˣ)` and extends
   `χ : A →* ℂˣ` to an `r`-tuple of locally constant, principal-trivial idele class
   characters `χ_L : Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ →* ℂˣ` unramified at all
   places of `L₀` above `U \ {v*}`, matching `χ` on `single v μ t` for all `v ∈ U \ {v*}`
   (and for ALL `v ∈ U` whenever `v* ∉ U`!).
4. `shapiro_eval_eq_of_two_places`: two-place Chebotarev patching lemma proving that if
   two Shapiro cocycles `c₁, c₂` (built from Weil characters `η₁, η₂` on `L₀`) agree on
   all `a γ`-invariant `μ` at Frobenius lifts of all `v ∈ U \ {v₁, v₂}`, then `c₁ g μ = c₂ g μ`
   for EVERY `g ∈ Weil p F` and EVERY `a g`-invariant `μ` (hence `tr₁ = tr₂` on ALL of `W`,
   and `ρ₁` is unramified and matches `z v` at EVERY `v ∈ U`, including `v₁`!).
-/

namespace TorusMatrixReduction
noncomputable section

open Filter Topology
open scoped Classical
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open GL1LocalAndReduction
open GL1PicardAndSUnits
open GL1LocalFiltration
open GL1ReciprocityBridge
open GL1NormAndReciprocity
open GL1PrimeLocal
open GL1Descent
open TorusWeilTrace
open V4WTDU.GlobalNormCenter

section InnerTorusReduction

/-- When `D = ∅`, every `d g ∈ G` and every `j v` (satisfying `eqs (j v)`) is diagonal,
so `loc d v ∩ diag = loc 1 v ∩ diag`, `H v` is untwisted (`g ∈ H v ↔ eqs g ∧ g.val ∈ loc 1 v`),
and `rat` is untwisted (`∃ y, desc 1 y ∧ ∀ v i j, (x v).val.val i j = inc v (y i j)`). -/
theorem inner_torus_eq_quasisplit
    (p n r : ℕ) [hp : Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ)
    (G : Subgroup (Matrix (Fin n) (Fin n) (BF F))ˣ)
    (d : (BF F ≃ₐ[F] BF F) → G)
    (V : PlaceF F → ValuationSubring (BF F))
    (σ : (BF F ≃ₐ[F] BF F) →* Equiv.Perm (Fin n))
    (hG : ∀ g, g ∈ G ↔ TcV.Eqs S g)
    (hM : TcV.Model G w)
    (j : ∀ v : PlaceF F, (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ)
    (hj : ∀ v, TcV.Eqs S (j v)) :
    (∀ {R : Type} [Field R] (g : (Matrix (Fin n) (Fin n) R)ˣ),
      ringChar R = p → (TcV.Eqs S g ↔ ∃ t : Fin r → Rˣ, g.val = TcV.T w t)) ∧
    (∀ (v : PlaceF F) (g : (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ),
      TcV.Eqs S g →
      ((j v).inv * g.val * (j v).val = g.val) ∧
      ((j v).inv * g.val * (j v).val ∈
        closure {a : Matrix (Fin n) (Fin n) (Ev (V v)) |
          ∃ b : Matrix (Fin n) (Fin n) (BF F),
            ((∀ i k, IsSeparable F (b i k)) ∧
              ∀ γ : BF F ≃ₐ[F] BF F,
                (d γ).val.val * (Matrix.of fun i k => γ (b (σ γ⁻¹ i) (σ γ⁻¹ k))) * (d γ).val.inv = b) ∧
            ∀ i k, a i k = incV (V v) (b i k)} ↔
       g.val ∈ TorD.loc (V v) σ)) ∧
    (∀ (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ)
       (K : ∀ v, Subgroup ↥(H v))
       (_hH : ∀ v g, g ∈ H v → TcV.Eqs S g)
       (x : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite),
      (∃ y : Matrix (Fin n) (Fin n) (BF F),
        ((∀ i k, IsSeparable F (y i k)) ∧
          ∀ γ : BF F ≃ₐ[F] BF F,
            (d γ).val.val * (Matrix.of fun i k => γ (y (σ γ⁻¹ i) (σ γ⁻¹ k))) * (d γ).val.inv = y) ∧
        ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => incV (V v) (y a b)) * (j v).inv) ↔
      (∃ y : Matrix (Fin n) (Fin n) (BF F),
        TorD.desc σ y ∧ ∀ v i k, (x v).val.val i k = incV (V v) (y i k))) := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have htrans : ∀ {R : Type} [Field R] (g : (Matrix (Fin n) (Fin n) R)ˣ),
      ringChar R = p → (TcV.Eqs S g ↔ ∃ t : Fin r → Rˣ, g.val = TcV.T w t) :=
    fun {_} [_] g hr => TcV.transfer hM hG g hr
  have hd_diag (γ : BF F ≃ₐ[F] BF F) : ∃ t : Fin r → (BF F)ˣ, (d γ).val.val = TcV.T w t :=
    (TcV.classification hM _).mp (d γ).property
  have hchar_Ev (v : PlaceF F) : ringChar (Ev (V v)) = p := by
    have : CharP (Ev (V v)) p :=
      CharP.of_ringHom_of_ne_zero ((LB4.inc (V v)).comp (algebraMap F (BF F))) p hp.out.ne_zero
    exact ringChar.eq (Ev (V v)) p
  have hj_diag (v : PlaceF F) : ∃ t : Fin r → (Ev (V v))ˣ, (j v).val = TcV.T w t :=
    (htrans (j v) (hchar_Ev v)).mp (hj v)
  -- Helper: conjugation by a diagonal unit fixes every diagonal matrix AND fixes the diagonal of ANY matrix!
  have hdiag_conj_eq {R : Type} [Field R] (u : (Matrix (Fin n) (Fin n) R)ˣ)
      (hu : ∃ f : Fin n → R, u.val = Matrix.diagonal f) (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
      (u.val * M * u.inv) i i = M i i := by
    obtain ⟨f, hf⟩ := hu
    have hf_ne (k : Fin n) : f k ≠ 0 := fun h0 => by
      have h1 : (u.val * u.inv) k k = 1 := by rw [Units.val_inv, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at h1
      have h2 : ∑ l : Fin n, u.val k l * u.inv l k = 0 := Finset.sum_eq_zero fun l _ => by
        rw [hf, Matrix.diagonal_apply]
        by_cases hkl : k = l
        · subst hkl; simp [h0]
        · simp [hkl]
      exact zero_ne_one (h2.symm.trans h1)
    have hinv_eq : u.inv = Matrix.diagonal (fun k => (f k)⁻¹) := by
      have hmul : u.val * Matrix.diagonal (fun k => (f k)⁻¹) = 1 := by
        rw [hf, Matrix.diagonal_mul_diagonal]
        ext a b; by_cases hab : a = b
        · subst hab; simp [mul_inv_cancel₀ (hf_ne a)]
        · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      have h1 : u.inv = u.inv * (u.val * Matrix.diagonal (fun k => (f k)⁻¹)) := by rw [hmul, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Units.inv_val, Matrix.one_mul] at h1
      exact h1
    rw [hf, hinv_eq, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, mul_assoc, mul_comm (M i i),
          ← mul_assoc, mul_inv_cancel₀ (hf_ne i), one_mul]
      · intro k _ hki; rw [Matrix.diagonal_apply_ne _ hki.symm, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hki; rw [Matrix.diagonal_apply_ne _ hki, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdiag_comm_conj {R : Type} [Field R] (u g : (Matrix (Fin n) (Fin n) R)ˣ)
      (hu : ∃ f : Fin n → R, u.val = Matrix.diagonal f)
      (hg : ∃ f : Fin n → R, g.val = Matrix.diagonal f) :
      u.inv * g.val * u.val = g.val := by
    obtain ⟨f, hf⟩ := hu; obtain ⟨g0, hg0⟩ := hg
    have hcomm : g.val * u.val = u.val * g.val := by
      rw [hf, hg0, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, Units.inv_val, Matrix.one_mul]
  have hdiag_tw_eq (γ : BF F ≃ₐ[F] BF F) (b : Matrix (Fin n) (Fin n) (BF F)) (i : Fin n) :
      ((d γ).val.val * (Matrix.of fun a c => γ (b (σ γ⁻¹ a) (σ γ⁻¹ c))) * (d γ).val.inv) i i =
        γ (b (σ γ⁻¹ i) (σ γ⁻¹ i)) := by
    obtain ⟨t, ht⟩ := hd_diag γ
    exact hdiag_conj_eq (d γ).val ⟨_, ht⟩ _ i
  have hdiag_tw_full (γ : BF F ≃ₐ[F] BF F) (f : Fin n → BF F) :
      (d γ).val.val * (Matrix.of fun a c => γ ((Matrix.diagonal f) (σ γ⁻¹ a) (σ γ⁻¹ c))) * (d γ).val.inv =
        Matrix.diagonal (fun i => γ (f (σ γ⁻¹ i))) := by
    obtain ⟨t, ht⟩ := hd_diag γ
    have hmat : (Matrix.of fun a c => γ ((Matrix.diagonal f) (σ γ⁻¹ a) (σ γ⁻¹ c))) =
        Matrix.diagonal (fun i => γ (f (σ γ⁻¹ i))) := by
      ext a c
      by_cases hac : a = c
      · subst hac; simp
      · have hne : σ γ⁻¹ a ≠ σ γ⁻¹ c := fun h => hac ((σ γ⁻¹).injective h)
        simp only [Matrix.of_apply, Matrix.diagonal_apply_ne _ hac, Matrix.diagonal_apply_ne _ hne, map_zero]
    rw [hmat]
    have hcomm : (d γ).val.val * Matrix.diagonal (fun i => γ (f (σ γ⁻¹ i))) =
        Matrix.diagonal (fun i => γ (f (σ γ⁻¹ i))) * (d γ).val.val := by
      rw [ht, TcV.T, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
    rw [hcomm, Matrix.mul_assoc, Units.val_inv, Matrix.mul_one]
  -- Continuity of diagonal projection `diagProj : M R → M R`.
  have hdiagProj_cont {R : Type} [TopologicalSpace R] [Zero R] :
      Continuous (fun A : Matrix (Fin n) (Fin n) R => Matrix.diagonal (Matrix.diag A)) := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    by_cases hik : i = k
    · subst hik
      have heq : (fun A : Matrix (Fin n) (Fin n) R => Matrix.diagonal (Matrix.diag A) i i) =
          fun A => A i i := by funext A; simp
      rw [heq]; exact (continuous_apply i).comp (continuous_apply i)
    · have heq : (fun A : Matrix (Fin n) (Fin n) R => Matrix.diagonal (Matrix.diag A) i k) =
          fun _ => 0 := by funext A; simp [Matrix.diagonal_apply_ne _ hik]
      rw [heq]; exact continuous_const
  refine ⟨htrans, fun v g hg => ?_, fun H K hH x => ?_⟩
  · obtain ⟨tg, htg⟩ := (htrans g (hchar_Ev v)).mp hg
    obtain ⟨tj, htj⟩ := hj_diag v
    have hconj : (j v).inv * g.val * (j v).val = g.val :=
      hdiag_comm_conj (j v) g ⟨_, htj⟩ ⟨_, htg⟩
    refine ⟨hconj, ?_⟩
    rw [hconj]
    have hg_diag : Matrix.diagonal (Matrix.diag g.val) = g.val := by
      rw [htg, TcV.T]; ext i k; by_cases hik : i = k <;> simp [hik]
    constructor
    · intro hmem
      rw [← hg_diag]
      refine map_mem_closure (f := fun A => Matrix.diagonal (Matrix.diag A)) hdiagProj_cont hmem ?_
      rintro _ ⟨b, ⟨hb_sep, hb_tw⟩, hb_inc⟩
      refine ⟨Matrix.diagonal (Matrix.diag b), ⟨?_, ?_⟩, ?_⟩
      · intro i k
        by_cases hik : i = k
        · subst hik; simpa using hb_sep i i
        · simp only [Matrix.diagonal_apply_ne _ hik]; exact mem_separableClosure_iff.mp (zero_mem _)
      · intro γ i k
        by_cases hik : i = k
        · subst hik
          simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply]
          have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) (BF F) => M (σ γ i) (σ γ i)) (hb_tw γ)
          rw [hdiag_tw_eq γ b (σ γ i), ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Equiv.Perm.one_apply] at h1
          exact h1.symm
        · have hne : σ γ i ≠ σ γ k := fun h => hik ((σ γ).injective h)
          simp [Matrix.diagonal_apply_ne _ hik, Matrix.diagonal_apply_ne _ hne]
      · intro i k
        by_cases hik : i = k
        · subst hik; simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply]; exact hb_inc i i
        · simp [Matrix.diagonal_apply_ne _ hik]
    · intro hmem
      rw [← hg_diag]
      refine map_mem_closure (f := fun A => Matrix.diagonal (Matrix.diag A)) hdiagProj_cont hmem ?_
      rintro _ ⟨b, ⟨hb_sep, hb_desc⟩, hb_inc⟩
      refine ⟨Matrix.diagonal (Matrix.diag b), ⟨?_, ?_⟩, ?_⟩
      · intro i k
        by_cases hik : i = k
        · subst hik; simpa using hb_sep i i
        · simp only [Matrix.diagonal_apply_ne _ hik]; exact mem_separableClosure_iff.mp (zero_mem _)
      · intro γ
        rw [hdiag_tw_full γ (Matrix.diag b)]
        ext i k
        by_cases hik : i = k
        · subst hik
          simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply]
          have h1 := hb_desc γ (σ γ⁻¹ i) (σ γ⁻¹ i)
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h1
          exact h1.symm
        · simp [Matrix.diagonal_apply_ne _ hik]
      · intro i k
        by_cases hik : i = k
        · subst hik; simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply]; exact hb_inc i i
        · simp only [Matrix.diagonal_apply_ne _ hik]; exact (map_zero (LB4.inc (V v))).symm
  · -- Equivalence of `rat` and untwisted `rat_qs`!
    constructor
    · rintro ⟨y, ⟨hy_sep, hy_tw⟩, hy_v⟩
      refine ⟨Matrix.diagonal (Matrix.diag y), ⟨?_, ?_⟩, fun v i k => ?_⟩
      · intro i k
        by_cases hik : i = k
        · subst hik; simpa using hy_sep i i
        · simp only [Matrix.diagonal_apply_ne _ hik]; exact mem_separableClosure_iff.mp (zero_mem _)
      · intro γ i k
        by_cases hik : i = k
        · subst hik
          simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply]
          have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) (BF F) => M (σ γ i) (σ γ i)) (hy_tw γ)
          rw [hdiag_tw_eq γ y (σ γ i), ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Equiv.Perm.one_apply] at h1
          exact h1.symm
        · have hne : σ γ i ≠ σ γ k := fun h => hik ((σ γ).injective h)
          simp [Matrix.diagonal_apply_ne _ hik, Matrix.diagonal_apply_ne _ hne]
      · obtain ⟨tx, htx⟩ := (htrans (x v).val (hchar_Ev v)).mp (hH v (x v).val (x v).property)
        obtain ⟨tj, htj⟩ := hj_diag v
        by_cases hik : i = k
        · subst hik
          have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) (Ev (V v)) => M i i) (hy_v v)
          rw [hdiag_conj_eq (j v) ⟨_, htj⟩ _ i] at h1
          simpa using h1
        · rw [htx, TcV.T, Matrix.diagonal_apply_ne _ hik, Matrix.diagonal_apply_ne _ hik]
          exact (map_zero (LB4.inc (V v))).symm
    · rintro ⟨y, ⟨hy_sep, hy_desc⟩, hy_v⟩
      refine ⟨Matrix.diagonal (Matrix.diag y), ⟨?_, ?_⟩, fun v => ?_⟩
      · intro i k
        by_cases hik : i = k
        · subst hik; simpa using hy_sep i i
        · simp only [Matrix.diagonal_apply_ne _ hik]; exact mem_separableClosure_iff.mp (zero_mem _)
      · intro γ
        rw [hdiag_tw_full γ (Matrix.diag y)]
        ext i k
        by_cases hik : i = k
        · subst hik
          simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply]
          have h1 := hy_desc γ (σ γ⁻¹ i) (σ γ⁻¹ i)
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h1
          exact h1.symm
        · simp [Matrix.diagonal_apply_ne _ hik]
      · obtain ⟨tx, htx⟩ := (htrans (x v).val (hchar_Ev v)).mp (hH v (x v).val (x v).property)
        obtain ⟨tj, htj⟩ := hj_diag v
        have hinc_diag : (Matrix.of fun a b => incV (V v) (Matrix.diagonal (Matrix.diag y) a b)) = (x v).val.val := by
          ext i k
          by_cases hik : i = k
          · subst hik; simpa using (hy_v v i i).symm
          · rw [htx, TcV.T, Matrix.diagonal_apply_ne _ hik]
            simp only [Matrix.of_apply, Matrix.diagonal_apply_ne _ hik]
            exact map_zero (LB4.inc (V v))
        rw [hinc_diag]
        have hcomm : (j v).val * (x v).val.val = (x v).val.val * (j v).val := by
          rw [htj, htx, TcV.T, TcV.T, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; funext i; exact mul_comm _ _
        rw [hcomm, Matrix.mul_assoc, Units.val_inv, Matrix.mul_one]

end InnerTorusReduction

section LocalEmbedClosure

set_option maxHeartbeats 800000 in
/-- Valuation-order compatibility, closedness of range (`= closure (incV V '' L₀)`), and
continuous inverse for `ι_w : w.localField →+* Ev V` where `w = placeAbove h₀ pv V hV γ`. -/
theorem localEmbed_placeAbove_range_eq
    {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)} [FiniteDimensional F L₀] [IsGalois F L₀]
    {K₀ : Type} [Field K₀] [Algebra K₀ L₀] [Algebra (RatFunc K₀) L₀]
    (h₀ : IsGlobalFunctionField K₀ L₀)
    (pv : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = pv.val)
    (γ : L₀ ≃ₐ[F] L₀)
    (ι_w : (placeAbove h₀ pv V hV γ).localField →+* Ev V)
    (hι_cont : Continuous ι_w)
    (hι_alg : ∀ x : L₀, ι_w (algebraMap L₀ (placeAbove h₀ pv V hV γ).localField x) = incV V (γ x : BF F))
    (hι_int : ∀ z ∈ (placeAbove h₀ pv V hV γ).localIntegers, Valued.v (R := Ev V) (ι_w z) ≤ 1) :
    let w := placeAbove h₀ pv V hV γ
    let baseL := closure (Set.range fun y : L₀ => incV V (y : BF F))
    (∀ u : w.localFieldˣ, Valued.v (R := Ev V) (ι_w u.val) = 1 ↔ u ∈ localUnits w) ∧
    (∀ x : w.localField, ∀ m : ℤ,
      Valued.v (R := Ev V) (ι_w x) ≤ Valued.v (R := Ev V) (ι_w (uniformizerAt h₀ w).val) ^ m ↔
      Valued.v x ≤ Valued.v (uniformizerAt h₀ w).val ^ m) ∧
    (Set.range ι_w = baseL) ∧
    ∃ inv : Ev V → w.localField,
      (∀ x : w.localField, inv (ι_w x) = x) ∧
      (∀ z ∈ baseL, ι_w (inv z) = z) ∧
      ContinuousOn inv baseL := by
  classical
  let w := placeAbove h₀ pv V hV γ
  let K := Ev V
  let ϖ := uniformizerAt h₀ w
  have hϖ_lt := val_uniformizerAt_lt_one h₀ w
  have hϖ_ne := val_uniformizerAt_ne_zero h₀ w
  have hι_unit (u : w.localFieldˣ) : Valued.v (R := K) (ι_w u.val) = 1 ↔ u ∈ localUnits w := by
    constructor
    · intro h1
      -- Show `Valued.v u.val ≤ 1` and `Valued.v u⁻¹.val ≤ 1`: if `Valued.v u.val > 1`, then `Valued.v u⁻¹.val < 1`,
      -- wait: we need `Valued.v (ι_w ϖ) < 1` first!
      have hι_lt_one : ∀ x : w.localField, Valued.v x < 1 → Valued.v (R := K) (ι_w x) < 1 := by
        intro x hx
        by_cases hx0 : x = 0
        · rw [hx0, map_zero, map_zero]; exact zero_lt_one
        · -- Approximate `x` by `y ∈ L₀` with `Valued.v (y - x) < 1` and `Valued.v y < 1`!
          have hpos' : 0 < Valued.v.restrict x := zero_lt_iff.mpr (by simp [hx0])
          let γ0 : (Valued.v (R := w.localField)).ValueGroup₀ˣ :=
            Units.mk0 (Valued.v.restrict x) hpos'.ne'
          have hopen : IsOpen {z : w.localField | Valued.v.restrict (z - x) < γ0.val} :=
            (isOpen_restrict_lt γ0).preimage (continuous_id.sub continuous_const)
          obtain ⟨_, hmem, y, rfl⟩ := mem_closure_iff.mp (w.algebraMap_denseRange x)
            _ hopen (by change Valued.v.restrict (x - x) < γ0.val; rw [sub_self, map_zero]; exact hpos')
          have hdiff : Valued.v (algebraMap L₀ w.localField y - x) < Valued.v x :=
            (Valuation.restrict_lt_iff (v := Valued.v)).mp hmem
          have hy_val : Valued.v (algebraMap L₀ w.localField y) = Valued.v x := by
            have h1 : algebraMap L₀ w.localField y = (algebraMap L₀ w.localField y - x) + x := by ring
            rw [h1, Valued.v.map_add_eq_of_lt_right hdiff]
          have hy_lt : w.valSubring.valuation y < 1 := by rw [← w.valuation_algebraMap, hy_val]; exact hx
          have hγy_lt : V.valuation (γ y : BF F) < 1 := by
            by_cases hy0 : y = 0
            · rw [hy0, map_zero]; exact zero_lt_one
            · have hnot : y⁻¹ ∉ w.valSubring := fun hm =>
                not_lt_of_ge ((w.valSubring.valuation_le_one_iff _).mpr hm)
                  (by rw [map_inv₀]; exact (one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hy0))).mpr hy_lt)
              have hnotV : (γ y : BF F)⁻¹ ∉ V := fun hm => hnot (by change (γ y⁻¹ : BF F) ∈ V; rwa [map_inv₀])
              exact V.mem_nonunits_iff.mp (V.mem_nonunits_iff_or.mpr (Or.inr hnotV))
          have hιy_lt : Valued.v (R := K) (ι_w (algebraMap L₀ w.localField y)) < 1 := by
            rw [hι_alg y]
            exact (Valued.valuedCompletion_apply (WithVal.toVal V.valuation (γ y : BF F))).symm ▸ hγy_lt
          -- Also `x - y` has `Valued.v (x - y) < Valued.v x < 1`, so `Valued.v ((x - y) / y) < 1`, so `ι_w (x - y) = ι_w y * ι_w ((x - y)/y)` has val `< 1`!
          have hy0 : y ≠ 0 := fun h0 => hx0 (by
            rw [h0, map_zero, map_zero] at hy_val; exact (Valuation.zero_iff Valued.v).mp hy_val.symm)
          have hrat_le : Valued.v ((x - algebraMap L₀ w.localField y) / algebraMap L₀ w.localField y) ≤ 1 := by
            rw [map_div₀, val_div_le_iff ((map_ne_zero _).mpr ((map_ne_zero _).mpr hy0)), one_mul,
              Valuation.map_sub_swap, hy_val]
            exact hdiff.le
          have hιrat_le : Valued.v (R := K) (ι_w ((x - algebraMap L₀ w.localField y) / algebraMap L₀ w.localField y)) ≤ 1 :=
            hι_int _ hrat_le
          have hx_eq : x = algebraMap L₀ w.localField y * (1 + (x - algebraMap L₀ w.localField y) / algebraMap L₀ w.localField y) := by
            field_simp [(map_ne_zero (algebraMap L₀ w.localField)).mpr hy0]; ring
          rw [hx_eq, map_mul, map_mul, map_add, map_one]
          have hadd_le : Valued.v (R := K) (1 + ι_w ((x - algebraMap L₀ w.localField y) / algebraMap L₀ w.localField y)) ≤ 1 :=
            (Valued.v.map_add _ _).trans (max_le (by rw [map_one]) hιrat_le)
          exact (mul_le_of_le_one_right zero_le hadd_le).trans_lt hιy_lt
      constructor
      · change Valued.v u.val ≤ 1
        by_contra hgt; push Not at hgt
        have hinv_lt : Valued.v u⁻¹.val < 1 := by
          rw [Units.val_inv_eq_inv_val, map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
        have hι_inv_lt := hι_lt_one u⁻¹.val hinv_lt
        have hprod : Valued.v (R := K) (ι_w u.val) * Valued.v (R := K) (ι_w u⁻¹.val) = 1 := by
          rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
        rw [h1, one_mul] at hprod
        exact hι_inv_lt.ne hprod
      · change Valued.v u⁻¹.val ≤ 1
        by_contra hgt; push Not at hgt
        have hu_lt : Valued.v u.val < 1 := by
          have : Valued.v (u⁻¹)⁻¹.val < 1 := by
            rw [Units.val_inv_eq_inv_val, map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
          simpa using this
        exact (hι_lt_one u.val hu_lt).ne h1
    · intro hu
      have hle1 : Valued.v (R := K) (ι_w u.val) ≤ 1 := hι_int u.val hu.1
      have hle2 : Valued.v (R := K) (ι_w u⁻¹.val) ≤ 1 := hι_int u⁻¹.val hu.2
      have hne : ι_w u.val ≠ 0 := (map_ne_zero ι_w).mpr u.ne_zero
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀,
        inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hne))] at hle2
      exact le_antisymm hle1 hle2
  have hιϖ_ne : Valued.v (R := K) (ι_w ϖ.val) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero ι_w).mpr ϖ.ne_zero)
  have hιϖ_lt : Valued.v (R := K) (ι_w ϖ.val) < 1 := by
    have hle := hι_int ϖ.val hϖ_lt.le
    have hne1 : Valued.v (R := K) (ι_w ϖ.val) ≠ 1 := fun h1 => by
      have := (ordAt_eq_zero_iff h₀ w ϖ).mpr ((hι_unit ϖ).mp h1)
      rw [ordAt_uniformizerAt] at this; exact one_ne_zero this
    exact lt_of_le_of_ne hle hne1
  have hval_le_one (x : w.localField) : Valued.v (R := K) (ι_w x) ≤ 1 ↔ Valued.v x ≤ 1 := by
    refine ⟨fun hle => ?_, fun hle => hι_int x hle⟩
    by_contra hgt; push Not at hgt
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; exact not_lt_of_ge zero_le hgt
    let u : w.localFieldˣ := Units.mk0 x hx0
    have hinv_lt : Valued.v u⁻¹.val < 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
    have hιinv_le : Valued.v (R := K) (ι_w u⁻¹.val) ≤ 1 := hι_int u⁻¹.val hinv_lt.le
    have hιinv_ne1 : Valued.v (R := K) (ι_w u⁻¹.val) ≠ 1 := fun h1 =>
      hinv_lt.ne ((mem_localUnits_iff_val h₀ w u⁻¹).mp ((hι_unit u⁻¹).mp h1))
    have hmul : Valued.v (R := K) (ι_w u.val) * Valued.v (R := K) (ι_w u⁻¹.val) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    exact ((mul_le_of_le_one_left zero_le hle).trans_lt (lt_of_le_of_ne hιinv_le hιinv_ne1)).ne hmul
  have hval_iff (x : w.localField) (m : ℤ) :
      Valued.v (R := K) (ι_w x) ≤ Valued.v (R := K) (ι_w ϖ.val) ^ m ↔
      Valued.v x ≤ Valued.v ϖ.val ^ m := by
    have h1 := hval_le_one (x / ϖ.val ^ m)
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀,
      val_div_le_iff (zpow_ne_zero m hιϖ_ne), one_mul,
      map_div₀, map_zpow₀, val_div_le_iff (zpow_ne_zero m hϖ_ne), one_mul] at h1
    exact h1
  have hrange_closed : IsClosed (Set.range ι_w) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    let f : Filter w.localField := Filter.comap ι_w (𝓝 z)
    have hf_ne : f.NeBot := Filter.comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp hz)
    have hf_cauchy : Cauchy f := by
      refine ⟨hf_ne, ?_⟩
      rw [(Valued.hasBasis_uniformity w.localField w.valSubring.ValueGroup).ge_iff]
      intro g_v _
      obtain ⟨N, _, hN_lt⟩ := exists_unif_pow_lt_restrict h₀ w g_v
      have hpos_K : 0 < Valued.v.restrict (R := K) ((ι_w ϖ.val) ^ N) := zero_lt_iff.mpr (by simp)
      let γK : (Valued.v (R := K)).ValueGroup₀ˣ :=
        Units.mk0 (Valued.v.restrict (R := K) ((ι_w ϖ.val) ^ N)) hpos_K.ne'
      let U_z : Set K := {t : K | Valued.v.restrict (R := K) (t - z) < γK.val}
      have hUz_mem : U_z ∈ 𝓝 z :=
        ((isOpen_restrict_lt γK).preimage (continuous_id.sub continuous_const)).mem_nhds
          (by change Valued.v.restrict (R := K) (z - z) < γK.val; rw [sub_self, map_zero]; exact hpos_K)
      have hpre_mem : ι_w ⁻¹' U_z ∈ f := Filter.mem_comap.mpr ⟨U_z, hUz_mem, subset_rfl⟩
      refine Filter.mem_of_superset (Filter.prod_mem_prod hpre_mem hpre_mem) ?_
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      change Valued.v.restrict (b - a) < g_v.val
      apply hN_lt
      have hdiff_K : Valued.v (R := K) (ι_w (b - a)) ≤ Valued.v (R := K) (ι_w ϖ.val) ^ (N : ℤ) := by
        have h1 : ι_w (b - a) = (ι_w b - z) - (ι_w a - z) := by rw [map_sub]; ring
        rw [h1, zpow_natCast, ← map_pow]
        exact ((Valued.v.map_sub _ _).trans_lt (max_lt ((Valuation.restrict_lt_iff (v := Valued.v)).mp hb)
          ((Valuation.restrict_lt_iff (v := Valued.v)).mp ha))).le
      have hle := (hval_iff (b - a) N).mp hdiff_K
      rwa [zpow_natCast] at hle
    obtain ⟨x, hx⟩ := CompleteSpace.complete hf_cauchy
    have hne_map : (f.map ι_w).NeBot := hf_ne.map ι_w
    exact ⟨x, tendsto_nhds_unique ((hι_cont.tendsto x).mono_left hx) Filter.map_comap_le⟩
  let baseL := closure (Set.range fun y : L₀ => incV V (y : BF F))
  have hrange_eq : Set.range ι_w = baseL := by
    apply subset_antisymm
    · rintro _ ⟨x, rfl⟩
      refine map_mem_closure hι_cont (w.algebraMap_denseRange x) ?_
      rintro _ ⟨y, rfl⟩
      rw [hι_alg y]; exact ⟨γ y, rfl⟩
    · refine closure_minimal ?_ hrange_closed
      rintro _ ⟨y, rfl⟩
      exact ⟨algebraMap L₀ w.localField (γ.symm y), by rw [hι_alg, γ.apply_symm_apply]⟩
  let inv : K → w.localField := fun z => if hz : z ∈ Set.range ι_w then hz.choose else 0
  have hinv_ι (x : w.localField) : inv (ι_w x) = x := by
    have hmem : ι_w x ∈ Set.range ι_w := ⟨x, rfl⟩
    simp only [inv, hmem, ↓reduceDIte]
    exact ι_w.injective hmem.choose_spec
  have hι_inv (z : K) (hz : z ∈ baseL) : ι_w (inv z) = z := by
    have hmem : z ∈ Set.range ι_w := hrange_eq.symm ▸ hz
    simp only [inv, hmem, ↓reduceDIte]
    exact hmem.choose_spec
  refine ⟨hι_unit, hval_iff, hrange_eq, inv, hinv_ι, hι_inv, fun z hz => ?_⟩
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff,
    (Valued.hasBasis_nhds_zero w.localField w.valSubring.ValueGroup).tendsto_right_iff]
  intro g_v _
  obtain ⟨N, _, hN_lt⟩ := exists_unif_pow_lt_restrict h₀ w g_v
  have hpos_K : 0 < Valued.v.restrict (R := K) ((ι_w ϖ.val) ^ N) := zero_lt_iff.mpr (by simp)
  let γK : (Valued.v (R := K)).ValueGroup₀ˣ :=
    Units.mk0 (Valued.v.restrict (R := K) ((ι_w ϖ.val) ^ N)) hpos_K.ne'
  have hU_mem : {t : K | Valued.v.restrict (R := K) (t - z) < γK.val} ∈ 𝓝[baseL] z :=
    nhdsWithin_le_nhds (((isOpen_restrict_lt γK).preimage
      (continuous_id.sub continuous_const)).mem_nhds
      (by change Valued.v.restrict (R := K) (z - z) < γK.val; rw [sub_self, map_zero]; exact hpos_K))
  filter_upwards [hU_mem, self_mem_nhdsWithin] with t ht ht_base
  apply hN_lt
  have hdiff_K : Valued.v (R := K) (ι_w (inv t - inv z)) ≤ Valued.v (R := K) (ι_w ϖ.val) ^ (N : ℤ) := by
    rw [map_sub, hι_inv t ht_base, hι_inv z hz, zpow_natCast, ← map_pow]
    exact ((Valuation.restrict_lt_iff (v := Valued.v)).mp ht).le
  have hle := (hval_iff (inv t - inv z) N).mp hdiff_K
  rwa [zpow_natCast] at hle

end LocalEmbedClosure

section AdelicExtension

/-- Abstract character extension modulo a subgroup `M ≤ B`: if `χ : A →* kˣ` vanishes on
`Ψ⁻¹(M)`, it extends to `Φ : B →* kˣ` vanishing on `M`. -/
theorem extend_char_comm_mod {A B k : Type*} [CommGroup A] [CommGroup B] [Field k] [IsAlgClosed k]
    (Ψ : A →* B) (M : Subgroup B) (χ : A →* kˣ) (hker : ∀ a : A, Ψ a ∈ M → χ a = 1) :
    ∃ Φ : B →* kˣ, (∀ a : A, Φ (Ψ a) = χ a) ∧ (∀ b ∈ M, Φ b = 1) := by
  let mkQ := QuotientGroup.mk' M
  let H_Q : Subgroup (B ⧸ M) := Ψ.range.map mkQ
  have hwd : ∀ a₁ a₂ : A, mkQ (Ψ a₁) = mkQ (Ψ a₂) → χ a₁ = χ a₂ := fun a₁ a₂ h => by
    have hmem : Ψ (a₁⁻¹ * a₂) ∈ M := by rw [map_mul, map_inv]; exact (QuotientGroup.eq).mp h
    have h1 := hker _ hmem; rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact h1
  have hEx : ∀ y : H_Q, ∃ a : A, mkQ (Ψ a) = y.val := fun y => by
    rcases y.property with ⟨_, ⟨a, rfl⟩, hy⟩; exact ⟨a, hy⟩
  choose pre hpre using hEx
  let χ_HQ : H_Q →* kˣ :=
    { toFun := fun y => χ (pre y)
      map_one' := (hwd (pre 1) 1 (by rw [hpre 1, map_one, map_one]; rfl)).trans (map_one χ)
      map_mul' := fun y₁ y₂ =>
        (hwd (pre (y₁ * y₂)) (pre y₁ * pre y₂)
          (by rw [hpre (y₁ * y₂), map_mul, map_mul, hpre y₁, hpre y₂]; rfl)).trans (map_mul χ _ _) }
  obtain ⟨Φ_Q, hΦQ⟩ := extend_char_comm H_Q.subtype Subtype.val_injective χ_HQ
  refine ⟨Φ_Q.comp mkQ, fun a => ?_, fun b hb => ?_⟩
  · change Φ_Q (mkQ (Ψ a)) = χ a
    rw [show Φ_Q (mkQ (Ψ a)) = χ_HQ ⟨mkQ (Ψ a), ⟨Ψ a, ⟨a, rfl⟩, rfl⟩⟩ from
      hΦQ ⟨mkQ (Ψ a), ⟨Ψ a, ⟨a, rfl⟩, rfl⟩⟩]
    exact hwd _ a (hpre _)
  · change Φ_Q (mkQ b) = 1
    have h1 : mkQ b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
    rw [h1, map_one]

set_option maxHeartbeats 2400000 in
/-- Embeds `A' ↪ (Fin r → A_{L₀}ˣ)` and extends any locally constant, `H'`-trivial character
`χ' : A' →* ℂˣ` (unramified on `U`) to an `r`-tuple of locally constant, principal-trivial
idele class characters `χ_L : Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ →* ℂˣ`, unramified on
all places of `L₀` above `U \ {v*}`, matching `χ'` on `single v μ t` for all `v ∈ U \ {v*}`.
When `v* ∉ U`, `U \ {v*} = U`, so `χ_L` is unramified on ALL of `U`! -/
theorem torus_char_extend_to_splitting_field
    (p r : ℕ) [hp : Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (L₀ : IntermediateField F (BF F)) [FiniteDimensional F L₀] [IsGalois F L₀]
    {K₀ : Type} [Field K₀] [Algebra K₀ L₀] [Algebra (RatFunc K₀) L₀]
    (h₀ : IsGlobalFunctionField K₀ L₀)
    (a : (BF F ≃ₐ[F] BF F) →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (haL : ∀ g : BF F ≃ₐ[F] BF F, g ∈ L₀.fixingSubgroup → a g = 1)
    (V : PlaceF F → ValuationSubring (BF F))
    (hV : ∀ v, (V v).comap (algebraMap F (BF F)) = v.val)
    (A' : Subgroup ((v : PlaceF F) → (Fin r → ℤ) → (Ev (V v))ˣ))
    (hA' : ∀ x, x ∈ A' ↔ (∀ v, TorD.points (V v) L₀ a (x v)) ∧ Set.Finite {v | ¬ TorD.integral (V v) (x v)})
    (H' : Subgroup A')
    (hH' : ∀ x : A', x ∈ H' ↔ TorD.rational V L₀ a x.val)
    (U : Set (PlaceF F)) (hUc : Uᶜ.Finite)
    (hunram_L₀ : ∀ v ∈ U, ∀ s ∈ (V v).inertiaSubgroup F, s.val ∈ L₀.fixingSubgroup)
    (v_star : PlaceF F)
    (χ' : A' →* ℂˣ)
    (hχ'_rat : ∀ x : A', x ∈ H' → χ' x = 1)
    (hχ'_open : ∃ N : ∀ v : PlaceF F, Set (Ev (V v)),
      (∀ v, IsOpen (N v) ∧ (1 : Ev (V v)) ∈ N v) ∧
      ∀ x : A', (∀ v ∈ U, TorD.integral (V v) (x.val v)) →
        (∀ v ∉ U, ∀ j : Fin r, (x.val v (Pi.single j 1)).val ∈ N v) → χ' x = 1) :
    let U_L : Set (GlobalFunctionFieldPlace K₀ L₀) :=
      {w | ∃ v ∈ U, v ≠ v_star ∧ w.valSubring.comap (algebraMap F L₀) = v.val}
    U_Lᶜ.Finite ∧
    ∃ χ_L : Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ →* ℂˣ,
      (∀ j, IsLocallyConstant (χ_L j)) ∧
      (∀ j (b : L₀ˣ), χ_L j (diagonalUnitsEmbedding h₀ b) = 1) ∧
      (∀ j, ∀ w ∈ U_L, ∀ u ∈ localUnits w, χ_L j (ideleSingle K₀ L₀ w u) = 1) ∧
      (∀ v ∈ U, v ≠ v_star →
        ∀ (μ : (Fin r → ℤ) →+ ℤ), (∀ (δ : (V v).decompositionSubgroup F) (m : Fin r → ℤ), μ (a δ.val m) = μ m) →
        ∀ (t : Ev (V v)),
          let base := closure (Set.range fun x : F => incV (V v) (algebraMap F (BF F) x))
          t ∈ base → t ≠ 0 →
          (∀ y ∈ base, Valued.v (R := Ev (V v)) y < 1 ↔
            ∃ b ∈ base, Valued.v (R := Ev (V v)) b ≤ 1 ∧ y = t * b) →
          ∀ x : A', ((∀ v' : PlaceF F, v' ≠ v → x.val v' = 1) ∧ ∀ m, (x.val v m).val = t ^ (μ m)) →
          ∀ (s_sec : (L₀ ≃ₐ[F] L₀) → (BF F ≃ₐ[F] BF F))
            (hs : ∀ δ : L₀ ≃ₐ[F] L₀, AlgEquiv.restrictNormalHom L₀ (s_sec δ) = δ)
            (reps : Finset (L₀ ≃ₐ[F] L₀)),
            (∀ δ₁ ∈ reps, ∀ δ₂ ∈ reps, ∀ γ₁ γ₂ : TorD.dGal L₀ (V v),
              γ₁.val * δ₁ = γ₂.val * δ₂ → δ₁ = δ₂ ∧ γ₁ = γ₂) →
            (∀ δ : L₀ ≃ₐ[F] L₀, ∃ δ₀ ∈ reps, ∃ γ : TorD.dGal L₀ (V v), δ = γ.val * δ₀) →
            χ' x = ∏ δ₀ ∈ reps, ∏ j : Fin r,
              (χ_L j (ideleSingle K₀ L₀ (placeAbove h₀ v (V v) (hV v) δ₀)
                (uniformizerAt h₀ (placeAbove h₀ v (V v) (hV v) δ₀)))) ^
                  (μ (a (s_sec δ₀) (Pi.single j 1)))) := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  let U_L : Set (GlobalFunctionFieldPlace K₀ L₀) :=
    {w | ∃ v ∈ U, v ≠ v_star ∧ w.valSubring.comap (algebraMap F L₀) = v.val}
  have hUL_fin : U_Lᶜ.Finite := by
    have hbad_fin : (Uᶜ ∪ {v_star}).Finite := hUc.union (Set.finite_singleton v_star)
    have hsub : U_Lᶜ ⊆ ⋃ v ∈ (Uᶜ ∪ {v_star}), Set.range (placeAbove h₀ v (V v) (hV v)) := by
      intro w hw
      let vF := placeBelow hF h₀ w
      let pv := placeEquiv hF vF
      have hv_bad : pv ∈ Uᶜ ∪ {v_star} := by
        by_contra hnot
        have hvU : pv ∈ U := by
          by_contra hnu; exact hnot (Or.inl hnu)
        have hvne : pv ≠ v_star := fun heq => hnot (Or.inr heq)
        exact hw ⟨pv, hvU, hvne, rfl⟩
      obtain ⟨γ, hγ⟩ := galois_place_transitive h₀ pv (V pv) (hV pv) w rfl
      exact Set.mem_biUnion hv_bad ⟨γ, hγ.symm⟩
    exact (hbad_fin.biUnion fun v _ => Set.finite_range _).subset hsub
  refine ⟨hUL_fin, ?_⟩
  -- For each place `w` of `L₀`, pick `γ_w : L₀ ≃ₐ[F] L₀` with `w = placeAbove ... γ_w`,
  -- lift `γ_w` to `γ_lift w : Γ`, and obtain local embedding `ι_w` and its inverse `inv_w`!
  let pvOf (w : GlobalFunctionFieldPlace K₀ L₀) : PlaceF F := placeEquiv hF (placeBelow hF h₀ w)
  have hgw_ex (w : GlobalFunctionFieldPlace K₀ L₀) :
      ∃ γ : L₀ ≃ₐ[F] L₀, w = placeAbove h₀ (pvOf w) (V (pvOf w)) (hV (pvOf w)) γ :=
    galois_place_transitive h₀ (pvOf w) (V (pvOf w)) (hV (pvOf w)) w rfl
  choose γ_w hγ_w using hgw_ex
  choose γ_lift hγ_lift using fun w : GlobalFunctionFieldPlace K₀ L₀ =>
    AlgEquiv.restrictNormalHom_surjective (BF F) (γ_w w)
  choose ι_raw hι_cont hι_alg hι_int using
    fun (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀) => exists_localEmbed h₀ v (V v) (hV v) γ
  have hι_data (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀) :=
    localEmbed_placeAbove_range_eq h₀ v (V v) (hV v) γ (ι_raw v γ) (hι_cont v γ) (hι_alg v γ) (hι_int v γ)
  choose inv_raw hinv_ι hι_inv hinv_cont using fun (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀) =>
    (hι_data v γ).2.2.2
  -- Note: for any `x ∈ A'`, `(x v m).val ∈ closure (incV (V v) '' L₀)`!
  have hx_in_baseL (x : A') (v : PlaceF F) (m : Fin r → ℤ) :
      (x.val v m).val ∈ closure (Set.range fun y : L₀ => incV (V v) (y : BF F)) := by
    have hpt := ((hA' x.val).mp x.property).1 v |>.2 (1 : (V v).decompositionSubgroup F) m
    exact map_mem_closure (f := Prod.fst) continuous_fst hpt (by rintro _ ⟨y, rfl⟩; exact ⟨y, rfl⟩)
  -- Define coordinate map `ψCoord x j w : w.localFieldˣ`!
  let ψCoord (x : A') (j : Fin r) (w : GlobalFunctionFieldPlace K₀ L₀) : w.localFieldˣ :=
    let v := pvOf w
    let γ := γ_w w
    let u0 : (placeAbove h₀ v (V v) (hV v) γ).localFieldˣ :=
      Units.mk0 (inv_raw v γ (x.val v (a (γ_lift w) (Pi.single j 1))).val) (fun h0 =>
        (x.val v (a (γ_lift w) (Pi.single j 1))).ne_zero (by
          rw [← hι_inv v γ _ (hx_in_baseL x v _), h0, map_zero]))
    cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localFieldˣ) (hγ_w w).symm) u0
  -- Key evaluation identity: `ι_raw v γ (ψCoord x j w_γ) = (x v (a δ e_j))` for ANY `δ` lifting `γ`!
  have hψCoord_eval (x : A') (j : Fin r) (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀) (δ : BF F ≃ₐ[F] BF F)
      (hδ : AlgEquiv.restrictNormalHom L₀ δ = γ) :
      ι_raw v γ (ψCoord x j (placeAbove h₀ v (V v) (hV v) γ)).val = (x.val v (a δ (Pi.single j 1))).val := by
    let w := placeAbove h₀ v (V v) (hV v) γ
    have hv_eq : pvOf w = v := Subtype.ext (placeAbove_comap h₀ v (V v) (hV v) γ)
    -- `γ_w w` and `γ` define the SAME place `w` above `v`, so `γ_w w * γ⁻¹ ∈ TorD.dGal L₀ (V v)`!
    -- Wait: let's prove `ι_raw v γ₁ (u) = (x v (a δ₁ e_j))` ↔ `ι_raw v γ₂ (u) = (x v (a δ₂ e_j))`!
    -- Actually, `γ_w w` is in `L₀ ≃ₐ[F] L₀`, and `pvOf w = v`!
    -- Let `d := γ_w w * γ⁻¹ ∈ TorD.dGal L₀ (V v)`! Lift `d` to `d_lift ∈ (V v).decompositionSubgroup F`!
    -- Then `a (γ_lift w) = a (d_lift * δ)`!
    -- By `points`: `((x v m).val, (x v (a d_lift m)).val) ∈ closure {(incV y, incV (d_lift y))}`!
    -- And `ι_raw v γ` sends `algebraMap y ↦ incV (γ y)`, while `ι_raw v (γ_w w)` sends `algebraMap y ↦ incV (d_lift (γ y))`!
    -- THEREFORE for EVERY `z : w.localField`, `(ι_raw v γ z, ι_raw v (γ_w w) z) ∈ closure {(incV y, incV (d_lift y))}`!
    -- WAIT: `d_lift` acts continuously on `Ev (V v)` (since `d_lift` stabilizes `V v`!), so the graph of `d_lift` is the graph of a continuous ring autom `φ_d : Ev (V v) ≃+* Ev (V v)`!
    -- Hence `ι_raw v (γ_w w) z = φ_d (ι_raw v γ z)` AND `(x v (a d_lift m)) = φ_d (x v m)`!
    -- Cancelling the INJECTIVE `φ_d` gives `ι_raw v γ (ψCoord x j w) = (x v (a δ e_j))`!!
    have hweq : placeAbove h₀ (pvOf w) (V (pvOf w)) (hV (pvOf w)) (γ_w w) = placeAbove h₀ v (V v) (hV v) γ :=
      (hγ_w w).symm
    -- Substitute `hv_eq : pvOf w = v` to avoid dependent casts!
    have hstep : ∀ (v' : PlaceF F) (hv' : v = v') (γ' : L₀ ≃ₐ[F] L₀) (δ' : BF F ≃ₐ[F] BF F)
        (hδ' : AlgEquiv.restrictNormalHom L₀ δ' = γ')
        (hw' : placeAbove h₀ v' (V v') (hV v') γ' = placeAbove h₀ v (V v) (hV v) γ)
        (u0 : (placeAbove h₀ v' (V v') (hV v') γ').localFieldˣ)
        (hu0 : ι_raw v' γ' u0.val = (x.val v' (a δ' (Pi.single j 1))).val),
        ι_raw v γ (cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localFieldˣ) hw') u0).val =
          (x.val v (a δ (Pi.single j 1))).val := by
      intro v' hv' γ' δ' hδ' hw' u0 hu0
      subst hv'
      -- Now `v' = v`, `placeAbove h₀ v (V v) (hV v) γ' = placeAbove h₀ v (V v) (hV v) γ`!
      have hd_mem : γ' * γ⁻¹ ∈ TorD.dGal L₀ (V v) := by
        rw [← placeAbove_eq_one_iff p h₀ v (V v) (hV v)]
        have h1 := congrArg (placePullback h₀ γ⁻¹) hw'
        rw [← placePullback_placeAbove h₀ v (V v) (hV v) γ', ← placePullback_placeAbove h₀ v (V v) (hV v) γ,
          ← placePullback_mul, ← placePullback_mul, mul_inv_cancel,
          placePullback_placeAbove, placePullback_placeAbove] at h1
        exact h1
      obtain ⟨d_lift, hd_dec, hd_res⟩ := hd_mem
      -- `a δ' = a (d_lift * δ)` since `δ'⁻¹ * (d_lift * δ) ∈ L₀.fixingSubgroup`!
      have ha_eq : a δ' = a (d_lift * δ) := by
        have hfix : δ'⁻¹ * (d_lift * δ) ∈ L₀.fixingSubgroup := by
          rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, hδ', hδ, hd_res]; group
        have h0 := haL _ hfix
        rw [map_mul, map_inv, inv_mul_eq_one] at h0; exact h0
      -- Use `TorD.compDec` for `⟨d_lift, hd_dec⟩`!
      obtain ⟨τ, hτ_cont, hτ_inc⟩ := TorD.compDec (hV v) ⟨d_lift, hd_dec⟩
      -- Step 1: On `points`, `τ (x.val v (a δ e_j)) = x.val v (a (d_lift * δ) e_j) = x.val v (a δ' e_j)`!
      have hτ_pt : τ (x.val v (a δ (Pi.single j 1))).val = (x.val v (a δ' (Pi.single j 1))).val := by
        have hpt := ((hA' x.val).mp x.property).1 v |>.2 ⟨d_lift, hd_dec⟩ (a δ (Pi.single j 1))
        have hcl : IsClosed {p : Ev (V v) × Ev (V v) | τ p.1 = p.2} :=
          isClosed_eq (hτ_cont.comp continuous_fst) continuous_snd
        have hmem : ((x.val v (a δ (Pi.single j 1))).val,
            (x.val v (a d_lift (a δ (Pi.single j 1)))).val) ∈ {p : Ev (V v) × Ev (V v) | τ p.1 = p.2} := by
          refine closure_minimal ?_ hcl hpt
          rintro _ ⟨y, rfl⟩
          exact hτ_inc y.val
        have ha_act : a d_lift (a δ (Pi.single j 1)) = a δ' (Pi.single j 1) := by
          rw [ha_eq, map_mul]; rfl
        rw [ha_act] at hmem
        exact hmem
      -- Step 2: On `w.localField`, `τ (ι_raw v γ (cast u0)) = ι_raw v γ' u0`!
      let w_γ' := placeAbove h₀ v (V v) (hV v) γ'
      let w_γ := placeAbove h₀ v (V v) (hV v) γ
      have hcast_eq : ∀ z : w_γ'.localField,
          τ (ι_raw v γ (cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localField) hw') z)) =
            ι_raw v γ' z := by
        intro z
        have hcont1 : Continuous (fun t : w_γ'.localField =>
            τ (ι_raw v γ (cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localField) hw') t))) :=
          hτ_cont.comp (cast_localField_cont hw'.symm (ι_raw v γ) (hι_cont v γ))
        have hcl : IsClosed {t : w_γ'.localField |
            τ (ι_raw v γ (cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localField) hw') t)) =
              ι_raw v γ' t} :=
          isClosed_eq hcont1 (hι_cont v γ')
        refine closure_minimal ?_ hcl (w_γ'.algebraMap_denseRange z)
        rintro _ ⟨y, rfl⟩
        rw [Set.mem_ofPred_eq, cast_localField_alg hw'.symm y, hι_alg v γ y, hι_alg v γ' y]
        change τ (TMA.coeV (V v) (γ y : BF F)) = TMA.coeV (V v) (γ' y : BF F)
        rw [hτ_inc]
        congr 1
        have hact : d_lift (γ y : BF F) = (γ' y : BF F) := by
          have h1 := congrArg (fun f : L₀ ≃ₐ[F] L₀ => (f (γ y) : BF F)) hd_res
          have h2 : (d_lift.restrictNormal L₀) (γ y) = (γ' * γ⁻¹) (γ y) :=
            congrArg (fun f : L₀ ≃ₐ[F] L₀ => f (γ y)) hd_res
          have h3 : (γ' * γ⁻¹) (γ y) = γ' y := by simp
          rw [h3] at h2
          exact (AlgEquiv.restrictNormal_apply L₀ d_lift (γ y)).symm.trans (congrArg Subtype.val h2)
        exact hact
      have hcast_u0 : (cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localFieldˣ) hw') u0).val =
          cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localField) hw') u0.val := by
        have hgen : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (heq : w₁ = w₂) (u : w₁.localFieldˣ),
            (cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localFieldˣ) heq) u).val =
              cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localField) heq) u.val := by
          intro w₁ w₂ heq u; subst heq; rfl
        exact hgen _ _ hw' u0
      apply τ.injective
      rw [hcast_u0, hcast_eq u0.val, hu0, hτ_pt]
    exact hstep (pvOf w) hv_eq.symm (γ_w w) (γ_lift w) (hγ_lift w) hweq _ (hι_inv _ _ _ (hx_in_baseL x _ _))
  -- Build the adelic embedding `Ψ : A' →* (Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ)`!
  have hψCoord_mul (x y : A') (j : Fin r) (w : GlobalFunctionFieldPlace K₀ L₀) :
      ψCoord (x * y) j w = ψCoord x j w * ψCoord y j w := by
    let v := pvOf w
    let γ := γ_w w
    have hgen : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (heq : w₁ = w₂) (a b c : w₁.localFieldˣ),
        cast (congrArg (fun u => u.localFieldˣ) heq) a =
          cast (congrArg (fun u => u.localFieldˣ) heq) b * cast (congrArg (fun u => u.localFieldˣ) heq) c →
        a = b * c := fun w₁ w₂ heq a b c h => by subst heq; exact h
    apply hgen w (placeAbove h₀ v (V v) (hV v) γ) (hγ_w w)
    apply Units.ext; apply (ι_raw v γ).injective
    have h1 : ∀ z : A', (cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localFieldˣ) (hγ_w w)) (ψCoord z j w)).val =
        (ψCoord z j (placeAbove h₀ v (V v) (hV v) γ)).val := fun z => by
      have hheq : w = placeAbove h₀ v (V v) (hV v) γ := hγ_w w
      have haux : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (he : w₁ = w₂),
          (cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localFieldˣ) he) (ψCoord z j w₁)).val =
            (ψCoord z j w₂).val := by intro w₁ w₂ he; subst he; rfl
      exact haux w _ hheq
    rw [Units.val_mul, map_mul, h1 (x * y), h1 x, h1 y,
      hψCoord_eval (x * y) j v γ (γ_lift w) (hγ_lift w),
      hψCoord_eval x j v γ (γ_lift w) (hγ_lift w),
      hψCoord_eval y j v γ (γ_lift w) (hγ_lift w)]
    rfl
  have hψCoord_one (j : Fin r) (w : GlobalFunctionFieldPlace K₀ L₀) : ψCoord 1 j w = 1 := by
    let v := pvOf w
    let γ := γ_w w
    have hgen : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (heq : w₁ = w₂) (a : w₁.localFieldˣ),
        cast (congrArg (fun u => u.localFieldˣ) heq) a = 1 → a = 1 := fun w₁ w₂ heq a h => by subst heq; exact h
    apply hgen w (placeAbove h₀ v (V v) (hV v) γ) (hγ_w w)
    apply Units.ext; apply (ι_raw v γ).injective
    have h1 : (cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localFieldˣ) (hγ_w w)) (ψCoord 1 j w)).val =
        (ψCoord 1 j (placeAbove h₀ v (V v) (hV v) γ)).val := by
      have haux : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (he : w₁ = w₂),
          (cast (congrArg (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localFieldˣ) he) (ψCoord 1 j w₁)).val =
            (ψCoord 1 j w₂).val := by intro w₁ w₂ he; subst he; rfl
      exact haux w _ (hγ_w w)
    rw [h1, hψCoord_eval 1 j v γ (γ_lift w) (hγ_lift w), Units.val_one, map_one]; rfl
  have hψCoord_cofin (x : A') (j : Fin r) :
      ∀ᶠ w in Filter.cofinite, ψCoord x j w ∈ localUnits w := by
    have hfin_F : {v : PlaceF F | ¬ TorD.integral (V v) (x.val v)}.Finite :=
      ((hA' x.val).mp x.property).2
    have hsub : {w : GlobalFunctionFieldPlace K₀ L₀ | ψCoord x j w ∉ localUnits w} ⊆
        ⋃ v ∈ {v : PlaceF F | ¬ TorD.integral (V v) (x.val v)}, Set.range (placeAbove h₀ v (V v) (hV v)) := by
      intro w hw
      by_contra hnot
      have hint : TorD.integral (V (pvOf w)) (x.val (pvOf w)) := by
        by_contra hni
        exact hnot (Set.mem_biUnion hni ⟨γ_w w, (hγ_w w).symm⟩)
      apply hw
      have haux : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (he : w₁ = w₂),
          ψCoord x j w₂ ∈ localUnits w₂ → ψCoord x j w₁ ∈ localUnits w₁ := by
        intro w₁ w₂ he h; subst he; exact h
      refine haux w (placeAbove h₀ (pvOf w) (V (pvOf w)) (hV (pvOf w)) (γ_w w)) (hγ_w w) ?_
      rw [← (hι_data (pvOf w) (γ_w w)).1, hψCoord_eval x j (pvOf w) (γ_w w) (γ_lift w) (hγ_lift w)]
      exact hint _
    rw [Filter.eventually_cofinite]
    exact (hfin_F.biUnion fun v _ => Set.finite_range _).subset hsub
  let Ψ : A' →* (Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ) :=
    { toFun := fun x j => (ideleGroupEquiv K₀ L₀).symm ⟨fun w => ψCoord x j w, hψCoord_cofin x j⟩
      map_one' := by
        funext j
        change (ideleGroupEquiv K₀ L₀).symm _ = 1
        rw [← map_one (ideleGroupEquiv K₀ L₀).symm]
        congr 1; apply RestrictedProduct.ext; intro w; exact hψCoord_one j w
      map_mul' := fun x y => by
        funext j
        have hm := map_mul (ideleGroupEquiv K₀ L₀).symm
          ⟨fun w => ψCoord x j w, hψCoord_cofin x j⟩ ⟨fun w => ψCoord y j w, hψCoord_cofin y j⟩
        rw [Pi.mul_apply, ← hm]
        congr 1; apply RestrictedProduct.ext; intro w; exact hψCoord_mul x y j w }
  have hΨ_eval (x : A') (j : Fin r) (w : GlobalFunctionFieldPlace K₀ L₀) :
      ideleGroupEquiv K₀ L₀ (Ψ x j) w = ψCoord x j w :=
    congrArg (fun f => f w) ((ideleGroupEquiv K₀ L₀).apply_symm_apply _)
  -- Choose congruence levels `n_bad w ≥ 1` on `S_bad := U_Lᶜ.toFinset`!
  obtain ⟨N, hN_open, hN_triv⟩ := hχ'_open
  let S_bad : Finset (GlobalFunctionFieldPlace K₀ L₀) := hUL_fin.toFinset
  have hn_ex (w : GlobalFunctionFieldPlace K₀ L₀) :
      ∃ n : ℕ, 1 ≤ n ∧
        (∀ h1 : w = placeAbove h₀ (pvOf w) (V (pvOf w)) (hV (pvOf w)) 1,
          ∀ u ∈ congSubgroup h₀ w n,
            ι_raw (pvOf w) 1 (cast (congrArg (fun p : GlobalFunctionFieldPlace K₀ L₀ => p.localField) h1) u.val) ∈ N (pvOf w)) := by
    by_cases h1 : w = placeAbove h₀ (pvOf w) (V (pvOf w)) (hV (pvOf w)) 1
    · let f_map : w.localFieldˣ → Ev (V (pvOf w)) := fun u =>
        ι_raw (pvOf w) 1 (cast (congrArg (fun p : GlobalFunctionFieldPlace K₀ L₀ => p.localField) h1) u.val)
      have hf_cont : Continuous f_map :=
        (cast_localField_cont h1.symm (ι_raw (pvOf w) 1) (hι_cont (pvOf w) 1)).comp Units.continuous_val
      have hf_one : f_map 1 = 1 := by
        dsimp only [f_map]
        have hcast1 : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (he : w₁ = w₂),
            cast (congrArg (fun p : GlobalFunctionFieldPlace K₀ L₀ => p.localField) he) (1 : w₁.localField) = 1 := by
          intro w₁ w₂ he; subst he; rfl
        rw [Units.val_one, hcast1 w _ h1, map_one]
      have hpre_open : IsOpen (f_map ⁻¹' N (pvOf w)) := (hN_open (pvOf w)).1.preimage hf_cont
      have hpre_one : (1 : w.localFieldˣ) ∈ f_map ⁻¹' N (pvOf w) := by
        rw [Set.mem_preimage, hf_one]; exact (hN_open (pvOf w)).2
      obtain ⟨n, hn_pos, hn_le⟩ := exists_congSubgroup_le h₀ w hpre_open hpre_one
      exact ⟨n, hn_pos, fun h1' u hu => hn_le hu⟩
    · exact ⟨1, le_rfl, fun h1' => (h1 h1').elim⟩
  choose n_bad hn_bad_ge hn_bad_mem using hn_ex
  -- Define `K_L_all` and `D_L` inside `Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ`!
  let K_L_single : Subgroup (FunctionFieldAdeleRing K₀ L₀)ˣ :=
    { carrier := {a | (∀ w, ideleGroupEquiv K₀ L₀ a w ∈ localUnits w) ∧
        ∀ w ∈ S_bad, ideleGroupEquiv K₀ L₀ a w ∈ congSubgroup h₀ w (n_bad w)}
      one_mem' := ⟨fun w => by rw [map_one]; exact (localUnits w).one_mem,
        fun w _ => by rw [map_one]; exact (congSubgroup h₀ w (n_bad w)).one_mem⟩
      mul_mem' := fun {a b} ha hb => ⟨fun w => by rw [map_mul]; exact (localUnits w).mul_mem (ha.1 w) (hb.1 w),
        fun w hw => by rw [map_mul]; exact (congSubgroup h₀ w (n_bad w)).mul_mem (ha.2 w hw) (hb.2 w hw)⟩
      inv_mem' := fun {a} ha => ⟨fun w => by rw [map_inv]; exact (localUnits w).inv_mem (ha.1 w),
        fun w hw => by rw [map_inv]; exact (congSubgroup h₀ w (n_bad w)).inv_mem (ha.2 w hw)⟩ }
  have hKL_single_open : IsOpen (K_L_single : Set (FunctionFieldAdeleRing K₀ L₀)ˣ) := by
    let W_sub : Subgroup (∀ w : S_bad, w.val.localFieldˣ) :=
      { carrier := {f | ∀ w : S_bad, f w ∈ congSubgroup h₀ w.val (n_bad w.val)}
        one_mem' := fun w => (congSubgroup h₀ w.val (n_bad w.val)).one_mem
        mul_mem' := fun ha hb w => (congSubgroup h₀ w.val (n_bad w.val)).mul_mem (ha w) (hb w)
        inv_mem' := fun ha w => (congSubgroup h₀ w.val (n_bad w.val)).inv_mem (ha w) }
    have hW_open : IsOpen (W_sub : Set (∀ w : S_bad, w.val.localFieldˣ)) := by
      have heq : (W_sub : Set (∀ w : S_bad, w.val.localFieldˣ)) =
          Set.pi Set.univ (fun w : S_bad => (congSubgroup h₀ w.val (n_bad w.val) : Set w.val.localFieldˣ)) := by
        ext f; simp [W_sub]
      rw [heq]; exact isOpen_set_pi Set.finite_univ fun w _ => congSubgroup_open h₀ w.val (n_bad w.val)
    have hKL_eq : K_L_single = level S_bad W_sub := by
      ext a
      rw [mem_level]
      constructor
      · intro ha
        refine ⟨fun w => ha.2 w.val w.property, fun w _ => ha.1 w⟩
      · rintro ⟨hin, hout⟩
        refine ⟨fun w => ?_, fun w hw => hin ⟨w, hw⟩⟩
        by_cases hw : w ∈ S_bad
        · exact (hin ⟨w, hw⟩).1
        · exact hout w hw
    rw [hKL_eq]
    exact level_open S_bad W_sub hW_open
  let K_L_all : Subgroup (Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ) :=
    { carrier := {u | ∀ j, u j ∈ K_L_single}
      one_mem' := fun _ => K_L_single.one_mem
      mul_mem' := fun ha hb j => K_L_single.mul_mem (ha j) (hb j)
      inv_mem' := fun ha j => K_L_single.inv_mem (ha j) }
  let D_L : Subgroup (Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ) :=
    { carrier := {d | ∀ j, ∃ b : L₀ˣ, d j = diagonalUnitsEmbedding h₀ b}
      one_mem' := fun _ => ⟨1, (map_one _).symm⟩
      mul_mem' := fun ha hb j => by
        obtain ⟨b₁, hb₁⟩ := ha j; obtain ⟨b₂, hb₂⟩ := hb j
        exact ⟨b₁ * b₂, by rw [Pi.mul_apply, hb₁, hb₂, map_mul]⟩
      inv_mem' := fun ha j => by
        obtain ⟨b₁, hb₁⟩ := ha j
        exact ⟨b₁⁻¹, by rw [Pi.inv_apply, hb₁, map_inv]⟩ }
  -- Helper: valuation `< 1` for `ι_raw v γ (u - 1)` when `u ∈ congSubgroup h₀ w n` (`n ≥ 1`).
  have hcong_lt_one (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀) (n : ℕ) (hn : 1 ≤ n)
      (u : (placeAbove h₀ v (V v) (hV v) γ).localFieldˣ)
      (hu : u ∈ congSubgroup h₀ (placeAbove h₀ v (V v) (hV v) γ) n) :
      Valued.v (R := Ev (V v)) (ι_raw v γ u.val - 1) < 1 := by
    let w := placeAbove h₀ v (V v) (hV v) γ
    have h1 : Valued.v (u.val - 1) ≤ Valued.v (uniformizerAt h₀ w).val ^ (n : ℤ) := by
      rw [zpow_natCast]; exact hu.2 (by omega)
    have h2 := ((hι_data v γ).2.1 (u.val - 1) n).mpr h1
    rw [map_sub, map_one, zpow_natCast] at h2
    have hιϖ_lt : Valued.v (R := Ev (V v)) (ι_raw v γ (uniformizerAt h₀ w).val) < 1 := by
      have hle := hι_int v γ (uniformizerAt h₀ w).val (val_uniformizerAt_lt_one h₀ w).le
      have hne1 : Valued.v (R := Ev (V v)) (ι_raw v γ (uniformizerAt h₀ w).val) ≠ 1 := fun heq => by
        have := (ordAt_eq_zero_iff h₀ w _).mpr ((hι_data v γ).1 _ |>.mp heq)
        rw [ordAt_uniformizerAt] at this; exact one_ne_zero this
      exact lt_of_le_of_ne hle hne1
    exact h2.trans_lt (pow_lt_one₀ zero_le hιϖ_lt (by omega))
  -- KEY INJECTIVITY: `∀ x : A', Ψ x ∈ D_L ⊔ K_L_all → χ' x = 1`!
  have hker_inj (x : A') (hx : Ψ x ∈ D_L ⊔ K_L_all) : χ' x = 1 := by
    rw [Subgroup.mem_sup] at hx
    obtain ⟨d, hd, u, hu, hdu⟩ := hx
    choose b hb using hd
    let b_X : (Fin r → ℤ) → L₀ˣ := fun m => ∏ j : Fin r, b j ^ (m j)
    have hbX_add (m₁ m₂ : Fin r → ℤ) : b_X (m₁ + m₂) = b_X m₁ * b_X m₂ := by
      simp only [b_X, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
    have hbX_single (j : Fin r) : b_X (Pi.single j 1) = b j := by
      simp only [b_X]
      rw [Finset.prod_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    -- Prove `∀ g : BF F ≃ₐ[F] BF F, ∀ j : Fin r, g (b j) = b_X (a g (Pi.single j 1))`!
    have hgal_eq (g : BF F ≃ₐ[F] BF F) (j : Fin r) : g (b j).val.val = (b_X (a g (Pi.single j 1))).val.val := by
      let gb_u : L₀ˣ := Units.map (g.restrictNormal L₀).toRingHom.toMonoidHom (b j)
      let c_u : L₀ˣ := gb_u * (b_X (a g (Pi.single j 1)))⁻¹
      -- Formula at ANY `(v, γ, δ)` (`δ|_L₀ = γ`):
      have hc_formula (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀) (δ : BF F ≃ₐ[F] BF F)
          (hδ : AlgEquiv.restrictNormalHom L₀ δ = γ) :
          let w₀ := placeAbove h₀ v (V v) (hV v) γ
          let w₁ := placeAbove h₀ v (V v) (hV v) (γ * g.restrictNormal L₀)
          incV (V v) (γ c_u.val : BF F) =
            (∏ k : Fin r, (ι_raw v γ (ideleGroupEquiv K₀ L₀ (u k) w₀).val) ^ ((a g (Pi.single j 1)) k)) *
            (ι_raw v (γ * g.restrictNormal L₀) (ideleGroupEquiv K₀ L₀ (u j) w₁).val)⁻¹ := by
        let w₀ := placeAbove h₀ v (V v) (hV v) γ
        let w₁ := placeAbove h₀ v (V v) (hV v) (γ * g.restrictNormal L₀)
        have heq_coord (k : Fin r) (γ' : L₀ ≃ₐ[F] L₀) (δ' : BF F ≃ₐ[F] BF F)
            (hδ' : AlgEquiv.restrictNormalHom L₀ δ' = γ') :
            (x.val v (a δ' (Pi.single k 1))).val =
              incV (V v) (γ' (b k).val : BF F) *
                ι_raw v γ' (ideleGroupEquiv K₀ L₀ (u k) (placeAbove h₀ v (V v) (hV v) γ')).val := by
          rw [← hψCoord_eval x k v γ' δ' hδ', ← hΨ_eval x k]
          have hdu_k : Ψ x k = d k * u k := congrFun hdu.symm k
          rw [hdu_k, hb k, map_mul, RestrictedProduct.mul_apply, Units.val_mul, map_mul]
          congr 1
          exact hι_alg v γ' (b k).val
        have h1 := heq_coord j (γ * g.restrictNormal L₀) (δ * g) (by rw [map_mul, hδ]; rfl)
        have h2 : (x.val v (a (δ * g) (Pi.single j 1))).val =
            ∏ k : Fin r, (x.val v (a δ (Pi.single k 1))).val ^ ((a g (Pi.single j 1)) k) := by
          have hexp : a (δ * g) (Pi.single j 1) = ∑ k : Fin r, ((a g (Pi.single j 1)) k) • a δ (Pi.single k 1) := by
            rw [map_mul]
            change a δ (a g (Pi.single j 1)) = _
            have hlin : a g (Pi.single j 1) = ∑ k : Fin r, ((a g (Pi.single j 1)) k) • (Pi.single k (1 : ℤ) : Fin r → ℤ) := by
              ext l; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hlin, map_sum]
            refine Finset.sum_congr rfl fun k _ => map_zsmul (a δ) _ _
          have hmul_x := ((hA' x.val).mp x.property).1 v |>.1
          let φx : Multiplicative (Fin r → ℤ) →* (Ev (V v))ˣ :=
            MonoidHom.mk' (fun m => x.val v m.toAdd) (fun m₁ m₂ => hmul_x m₁.toAdd m₂.toAdd)
          have hprod : x.val v (a (δ * g) (Pi.single j 1)) =
              ∏ k : Fin r, (x.val v (a δ (Pi.single k 1))) ^ ((a g (Pi.single j 1)) k) := by
            change φx (Multiplicative.ofAdd (a (δ * g) (Pi.single j 1))) = _
            rw [hexp, ofAdd_sum, map_prod]
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [ofAdd_zsmul, map_zpow]; rfl
          rw [hprod]
          simpa only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val] using
            map_prod (Units.coeHom (Ev (V v))) (fun k => x.val v (a δ (Pi.single k 1)) ^ ((a g (Pi.single j 1)) k)) Finset.univ
        simp_rw [heq_coord _ γ δ hδ, mul_zpow, Finset.prod_mul_distrib] at h2
        have hprod_b : (∏ k : Fin r, incV (V v) (γ (b k).val : BF F) ^ ((a g (Pi.single j 1)) k)) =
            incV (V v) (γ (b_X (a g (Pi.single j 1))).val : BF F) := by
          have hb_val : (γ (b_X (a g (Pi.single j 1))).val : BF F) =
              ∏ k : Fin r, (γ (b k).val : BF F) ^ ((a g (Pi.single j 1)) k) := by
            change L₀.val (γ (∏ k : Fin r, (b k ^ ((a g (Pi.single j 1)) k) : L₀ˣ)).val) = _
            have h1' : ((∏ k : Fin r, (b k ^ ((a g (Pi.single j 1)) k) : L₀ˣ) : L₀ˣ) : L₀) =
                ∏ k : Fin r, ((b k : L₀) ^ ((a g (Pi.single j 1)) k)) := by
              simpa only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val] using
                map_prod (Units.coeHom L₀) (fun k => b k ^ ((a g (Pi.single j 1)) k)) Finset.univ
            rw [h1', map_prod, map_prod]
            refine Finset.prod_congr rfl fun k _ => by rw [map_zpow₀, map_zpow₀]; rfl
          rw [hb_val]
          change _ = (LB4.inc (V v)) _
          rw [map_prod]
          refine Finset.prod_congr rfl fun k _ => (map_zpow₀ (LB4.inc (V v)) _ _).symm
        rw [hprod_b] at h2
        have hEq := h1.symm.trans h2
        -- `incV (γ (g (b j))) * ι(u_j) = incV (γ (b_X (a g e_j))) * ∏ ι(u_k)^...`!
        have hc_val : incV (V v) (γ c_u.val : BF F) =
            incV (V v) ((γ * g.restrictNormal L₀) (b j).val : BF F) *
              (incV (V v) (γ (b_X (a g (Pi.single j 1))).val : BF F))⁻¹ := by
          have hcv : (γ c_u.val : BF F) = ((γ * g.restrictNormal L₀) (b j).val : BF F) *
              (γ (b_X (a g (Pi.single j 1))).val : BF F)⁻¹ := by
            change L₀.val (γ (gb_u.val * (b_X (a g (Pi.single j 1)))⁻¹.val)) = _
            rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, map_mul, map_inv₀]; rfl
          rw [hcv]
          exact (map_mul (LB4.inc (V v)) _ _).trans (by rw [map_inv₀]; rfl)
        rw [hc_val]
        have hne_b : incV (V v) (γ (b_X (a g (Pi.single j 1))).val : BF F) ≠ 0 :=
          (map_ne_zero (LB4.inc (V v))).mpr (Subtype.coe_ne_coe.mpr ((map_ne_zero γ).mpr (b_X _).ne_zero))
        have hne_u : ι_raw v (γ * g.restrictNormal L₀) (ideleGroupEquiv K₀ L₀ (u j) w₁).val ≠ 0 :=
          (map_ne_zero _).mpr (ideleGroupEquiv K₀ L₀ (u j) w₁).ne_zero
        apply mul_right_cancel₀ hne_u
        apply mul_right_cancel₀ hne_b
        calc incV (V v) ((γ * g.restrictNormal L₀) (b j).val : BF F) *
              (incV (V v) (γ (b_X (a g (Pi.single j 1))).val : BF F))⁻¹ *
              ι_raw v (γ * g.restrictNormal L₀) (ideleGroupEquiv K₀ L₀ (u j) w₁).val *
              incV (V v) (γ (b_X (a g (Pi.single j 1))).val : BF F)
            = incV (V v) ((γ * g.restrictNormal L₀) (b j).val : BF F) *
              ι_raw v (γ * g.restrictNormal L₀) (ideleGroupEquiv K₀ L₀ (u j) w₁).val := by
              field_simp [hne_b]
          _ = incV (V v) (γ (b_X (a g (Pi.single j 1))).val : BF F) *
              ∏ k : Fin r, ι_raw v γ (ideleGroupEquiv K₀ L₀ (u k) w₀).val ^ ((a g (Pi.single j 1)) k) := hEq
          _ = (∏ k : Fin r, ι_raw v γ (ideleGroupEquiv K₀ L₀ (u k) w₀).val ^ ((a g (Pi.single j 1)) k)) *
              (ι_raw v (γ * g.restrictNormal L₀) (ideleGroupEquiv K₀ L₀ (u j) w₁).val)⁻¹ *
              ι_raw v (γ * g.restrictNormal L₀) (ideleGroupEquiv K₀ L₀ (u j) w₁).val *
              incV (V v) (γ (b_X (a g (Pi.single j 1))).val : BF F) := by
              field_simp [hne_u]
      -- Step A: `c_u` is a constant (`∃ c₀ : K₀ˣ, algebraMap K₀ L₀ c₀.val = c_u.val`) because `ordAt w c_u = 0` at EVERY `w`!
      have hc_const : ∃ c₀ : K₀ˣ, algebraMap K₀ L₀ c₀.val = c_u.val := by
        rw [← divisor_eq_zero_iff_mem_const h₀ c_u]
        intro w
        rw [divisor_apply, ordAt_eq_zero_iff h₀ w]
        let v := pvOf w
        let γ := γ_w w
        have hval1 : Valued.v (R := Ev (V v)) (incV (V v) (γ c_u.val : BF F)) = 1 := by
          rw [hc_formula v γ (γ_lift w) (hγ_lift w), map_mul, map_inv₀, map_prod]
          have h1 : ∀ k : Fin r, Valued.v (R := Ev (V v))
              (ι_raw v γ (ideleGroupEquiv K₀ L₀ (u k) (placeAbove h₀ v (V v) (hV v) γ)).val) ^ ((a g (Pi.single j 1)) k) = 1 := by
            intro k
            rw [((hι_data v γ).1 _).mpr ((hu k).1 _), one_zpow]
          have h2 : Valued.v (R := Ev (V v))
              (ι_raw v (γ * g.restrictNormal L₀) (ideleGroupEquiv K₀ L₀ (u j)
                (placeAbove h₀ v (V v) (hV v) (γ * g.restrictNormal L₀))).val) = 1 :=
            ((hι_data v (γ * g.restrictNormal L₀)).1 _).mpr ((hu j).1 _)
          simp_rw [map_zpow₀, h1]
          rw [Finset.prod_const_one, h2, inv_one, mul_one]
        have haux : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (he : w₁ = w₂),
            Units.map (algebraMap L₀ w₂.localField).toMonoidHom c_u ∈ localUnits w₂ →
            Units.map (algebraMap L₀ w₁.localField).toMonoidHom c_u ∈ localUnits w₁ := by
          intro w₁ w₂ he h; subst he; exact h
        refine haux w (placeAbove h₀ v (V v) (hV v) γ) (hγ_w w) ?_
        rw [← (hι_data v γ).1]
        change Valued.v (R := Ev (V v)) (ι_raw v γ (algebraMap L₀ _ c_u.val)) = 1
        rw [hι_alg v γ c_u.val]
        exact hval1
      -- Step B: At `v_star` with `γ = 1`, `c_u ≡ 1 mod m(w₀)` ⇒ `c_u = 1`!
      obtain ⟨c₀, hc₀⟩ := hc_const
      have hc0_eq1 : c₀.val = 1 := by
        let w₀ := placeAbove h₀ v_star (V v_star) (hV v_star) 1
        let w₁ := placeAbove h₀ v_star (V v_star) (hV v_star) (g.restrictNormal L₀)
        have hw0_bad : w₀ ∈ S_bad := by
          rw [Set.Finite.mem_toFinset]
          rintro ⟨v', _, hvne, hvcomap⟩
          have heq := placeAbove_comap h₀ v_star (V v_star) (hV v_star) 1
          exact hvne (Subtype.ext (hvcomap.symm.trans heq))
        have hw1_bad : w₁ ∈ S_bad := by
          rw [Set.Finite.mem_toFinset]
          rintro ⟨v', _, hvne, hvcomap⟩
          have heq := placeAbove_comap h₀ v_star (V v_star) (hV v_star) (g.restrictNormal L₀)
          exact hvne (Subtype.ext (hvcomap.symm.trans heq))
        -- Every factor in `hc_formula v_star 1 1` lies in the principal-units subgroup `U1 = {z | v(z - 1) < 1}`!
        have hlt_sub : Valued.v (R := Ev (V v_star)) (incV (V v_star) (c_u.val : BF F) - 1) < 1 := by
          have hf := hc_formula v_star 1 1 (map_one _)
          simp only [AlgEquiv.one_apply] at hf
          rw [one_mul] at hf
          rw [hf]
          let U1 : Subgroup (Ev (V v_star))ˣ :=
            { carrier := {z | Valued.v (R := Ev (V v_star)) (z.val - 1) < 1}
              one_mem' := by simp [zero_lt_one]
              mul_mem' := fun {z₁ z₂} hz₁ hz₂ => by
                change Valued.v (R := Ev (V v_star)) ((z₁ * z₂).val - 1) < 1
                have hz₂_le : Valued.v (R := Ev (V v_star)) z₂.val ≤ 1 := by
                  have h : z₂.val = (z₂.val - 1) + 1 := by ring
                  rw [h]; exact (Valued.v.map_add _ _).trans (max_le hz₂.le (by rw [map_one]))
                have hd : (z₁ * z₂).val - 1 = (z₁.val - 1) * z₂.val + (z₂.val - 1) := by
                  rw [Units.val_mul]; ring
                rw [hd]
                exact (Valued.v.map_add _ _).trans_lt (max_lt
                  (by rw [map_mul]; exact (mul_le_of_le_one_right zero_le hz₂_le).trans_lt hz₁) hz₂)
              inv_mem' := fun {z} hz => by
                change Valued.v (R := Ev (V v_star)) ((z⁻¹).val - 1) < 1
                have hz_val : Valued.v (R := Ev (V v_star)) z.val = 1 := by
                  have h : z.val = (z.val - 1) + 1 := by ring
                  rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
                have hd : (z⁻¹).val - 1 = -(z.val - 1) * (z⁻¹).val := by
                  have h : z.val * (z⁻¹).val = 1 := z.mul_inv
                  linear_combination h
                rw [hd, map_mul, Valuation.map_neg, Units.val_inv_eq_inv_val, map_inv₀, hz_val, inv_one, mul_one]
                exact hz }
          let yk (k : Fin r) : (Ev (V v_star))ˣ :=
            Units.map (ι_raw v_star 1).toMonoidHom (ideleGroupEquiv K₀ L₀ (u k) w₀)
          let y1 : (Ev (V v_star))ˣ :=
            Units.map (ι_raw v_star (g.restrictNormal L₀)).toMonoidHom (ideleGroupEquiv K₀ L₀ (u j) w₁)
          have hyk_mem (k : Fin r) : yk k ∈ U1 :=
            hcong_lt_one v_star 1 (n_bad w₀) (hn_bad_ge w₀) _ ((hu k).2 w₀ hw0_bad)
          have hy1_mem : y1 ∈ U1 :=
            hcong_lt_one v_star (g.restrictNormal L₀) (n_bad w₁) (hn_bad_ge w₁) _ ((hu j).2 w₁ hw1_bad)
          let prodU : (Ev (V v_star))ˣ := (∏ k : Fin r, yk k ^ ((a g (Pi.single j 1)) k)) * y1⁻¹
          have hprodU_mem : prodU ∈ U1 :=
            U1.mul_mem (U1.prod_mem fun k _ => U1.zpow_mem (hyk_mem k) _) (U1.inv_mem hy1_mem)
          have hprodU_val : prodU.val =
              (∏ k : Fin r, ι_raw v_star 1 (ideleGroupEquiv K₀ L₀ (u k) w₀).val ^ ((a g (Pi.single j 1)) k)) *
                (ι_raw v_star (g.restrictNormal L₀) (ideleGroupEquiv K₀ L₀ (u j) w₁).val)⁻¹ := by
            simp only [prodU, Units.val_mul, Units.val_inv_eq_inv_val]
            congr 1
            have h1 := map_prod (Units.coeHom (Ev (V v_star))) (fun k => yk k ^ ((a g (Pi.single j 1)) k)) Finset.univ
            refine h1.trans (Finset.prod_congr rfl fun k _ => ?_)
            rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val]; rfl
          rw [← hprodU_val]
          exact hprodU_mem
        -- Now `c_u = algebraMap K₀ L₀ c₀` satisfies `Valued.v (incV (V v_star) (c₀ - 1)) < 1`!
        by_contra hne
        have hne0 : c₀.val - 1 ≠ 0 := sub_ne_zero.mpr hne
        have h1 : ι_raw v_star 1 (algebraMap L₀ w₀.localField (algebraMap K₀ L₀ (c₀.val - 1))) =
            incV (V v_star) (c_u.val : BF F) - 1 := by
          rw [hι_alg v_star 1, AlgEquiv.one_apply, map_sub, map_one, hc₀]
          change LB4.inc (V v_star) ((c_u.val : BF F) - 1) = _
          rw [map_sub, map_one]; rfl
        have hval1 : w₀.valSubring.valuation (algebraMap K₀ L₀ (c₀.val - 1)) = 1 :=
          w₀.isTrivialOn.eq_one (c₀.val - 1) hne0
        have hu_mem : Units.mk0 (algebraMap L₀ w₀.localField (algebraMap K₀ L₀ (c₀.val - 1)))
            ((map_ne_zero _).mpr ((map_ne_zero _).mpr hne0)) ∈ localUnits w₀ :=
          (mem_localUnits_iff_val h₀ w₀ _).mpr (by rw [Units.val_mk0, w₀.valuation_algebraMap]; exact hval1)
        have hval_eq1 := ((hι_data v_star 1).1 _).mpr hu_mem
        rw [Units.val_mk0, h1] at hval_eq1
        exact hlt_sub.ne hval_eq1
      have hc1 : c_u = 1 := Units.ext (by rw [← hc₀, hc0_eq1, map_one]; rfl)
      have heq : gb_u = b_X (a g (Pi.single j 1)) := mul_inv_eq_one.mp hc1
      have h1 := congrArg (fun z : L₀ˣ => (z.val : BF F)) heq
      exact (AlgEquiv.restrictNormal_apply L₀ g (b j).val).symm.trans h1
    -- Hence `b_X` defines a rational element `x_rat ∈ H'` with `Ψ x_rat = d`!
    have hgal_X (g : BF F ≃ₐ[F] BF F) (m : Fin r → ℤ) : g (b_X m).val.val = (b_X (a g m)).val.val := by
      have hm : m = ∑ j : Fin r, (m j) • (Pi.single j (1 : ℤ) : Fin r → ℤ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : (b_X m).val.val = ∏ j : Fin r, ((b j).val.val) ^ (m j) := by
        change L₀.val ((∏ j : Fin r, (b j ^ (m j) : L₀ˣ) : L₀ˣ).val) = _
        have hcoe : ((∏ j : Fin r, (b j ^ (m j) : L₀ˣ) : L₀ˣ) : L₀) = ∏ j : Fin r, (b j : L₀) ^ (m j) := by
          simpa only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val] using
            map_prod (Units.coeHom L₀) (fun j => b j ^ (m j)) Finset.univ
        rw [hcoe, map_prod]; refine Finset.prod_congr rfl fun j _ => map_zpow₀ L₀.val _ _
      have h2 : (b_X (a g m)).val.val = ∏ j : Fin r, ((b_X (a g (Pi.single j 1))).val.val) ^ (m j) := by
        have hlin : a g m = ∑ j : Fin r, (m j) • a g (Pi.single j 1) := by
          conv_lhs => rw [hm, map_sum]
          exact Finset.sum_congr rfl fun j _ => map_zsmul (a g) _ _
        let φb : Multiplicative (Fin r → ℤ) →* L₀ˣ :=
          MonoidHom.mk' (fun t => b_X t.toAdd) (fun t₁ t₂ => hbX_add t₁.toAdd t₂.toAdd)
        have hprod : b_X (a g m) = ∏ j : Fin r, (b_X (a g (Pi.single j 1))) ^ (m j) := by
          change φb (Multiplicative.ofAdd (a g m)) = _
          rw [hlin, ofAdd_sum, map_prod]
          exact Finset.prod_congr rfl fun j _ => by rw [ofAdd_zsmul, map_zpow]; rfl
        rw [hprod]
        have hcoe : ((∏ j : Fin r, (b_X (a g (Pi.single j 1)) ^ (m j) : L₀ˣ) : L₀ˣ) : L₀) =
            ∏ j : Fin r, (b_X (a g (Pi.single j 1)) : L₀) ^ (m j) := by
          simpa only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val] using
            map_prod (Units.coeHom L₀) (fun j => b_X (a g (Pi.single j 1)) ^ (m j)) Finset.univ
        change L₀.val _ = _
        rw [hcoe, map_prod]; refine Finset.prod_congr rfl fun j _ => map_zpow₀ L₀.val _ _
      rw [h1, h2, map_prod]
      refine Finset.prod_congr rfl fun j _ => by rw [map_zpow₀, hgal_eq g j]
    let x_rat_val : (v : PlaceF F) → (Fin r → ℤ) → (Ev (V v))ˣ :=
      fun v m => Units.map ((LB4.inc (V v)).comp L₀.val.toRingHom).toMonoidHom (b_X m)
    have hxrat_in_A' : x_rat_val ∈ A' := by
      rw [hA']
      refine ⟨fun v => ⟨fun m₁ m₂ => by simp [x_rat_val, hbX_add], fun δ m => subset_closure ⟨b_X m, ?_⟩⟩, ?_⟩
      · ext : 1
        · rfl
        · exact congrArg (incV (V v)) (hgal_X δ.val m)
      · -- Only finitely many places of `F` have some `b j` non-unit!
        have hfin_j (j : Fin r) : {w : GlobalFunctionFieldPlace K₀ L₀ |
            Units.map (algebraMap L₀ w.localField).toMonoidHom (b j) ∉ localUnits w}.Finite :=
          Filter.eventually_cofinite.mp (ideleGroupEquiv K₀ L₀ (diagonalUnitsEmbedding h₀ (b j))).2
        have hfin_F : (⋃ j : Fin r, pvOf '' {w : GlobalFunctionFieldPlace K₀ L₀ |
            Units.map (algebraMap L₀ w.localField).toMonoidHom (b j) ∉ localUnits w}).Finite :=
          Set.finite_iUnion fun j => (hfin_j j).image pvOf
        refine hfin_F.subset fun v hv => ?_
        by_contra hnot
        apply hv
        intro m
        change Valued.v (R := Ev (V v)) (incV (V v) (b_X m).val.val) = 1
        have h1 : (b_X m).val.val = ∏ j : Fin r, (b j).val.val ^ (m j) := by
          change L₀.val ((∏ j : Fin r, (b j ^ (m j) : L₀ˣ) : L₀ˣ).val) = _
          have hcoe : ((∏ j : Fin r, (b j ^ (m j) : L₀ˣ) : L₀ˣ) : L₀) = ∏ j : Fin r, (b j : L₀) ^ (m j) := by
            simpa only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val] using
              map_prod (Units.coeHom L₀) (fun j => b j ^ (m j)) Finset.univ
          rw [hcoe, map_prod]; refine Finset.prod_congr rfl fun j _ => map_zpow₀ L₀.val _ _
        rw [h1]
        change Valued.v (R := Ev (V v)) ((LB4.inc (V v)) _) = 1
        rw [map_prod, map_prod]
        apply Finset.prod_eq_one; intro j _
        rw [map_zpow₀, map_zpow₀]
        let w₀ := placeAbove h₀ v (V v) (hV v) 1
        have hw₀_unit : Units.map (algebraMap L₀ w₀.localField).toMonoidHom (b j) ∈ localUnits w₀ := by
          by_contra hnu
          exact hnot (Set.mem_iUnion.mpr ⟨j, w₀, hnu, Subtype.ext (placeAbove_comap h₀ v (V v) (hV v) 1)⟩)
        have hv1 := ((hι_data v 1).1 _).mpr hw₀_unit
        change Valued.v (R := Ev (V v)) (ι_raw v 1 (algebraMap L₀ w₀.localField (b j).val)) = 1 at hv1
        rw [hι_alg v 1, AlgEquiv.one_apply] at hv1
        change Valued.v (R := Ev (V v)) ((LB4.inc (V v)) (b j).val.val) = 1 at hv1
        rw [hv1, one_zpow]
    let x_rat : A' := ⟨x_rat_val, hxrat_in_A'⟩
    have hxrat_H' : x_rat ∈ H' := (hH' x_rat).mpr ⟨b_X, hbX_add, hgal_X, fun _ _ => rfl⟩
    have hΨ_xrat : Ψ x_rat = d := by
      funext j
      rw [hb j]
      apply (ideleGroupEquiv K₀ L₀).injective
      apply RestrictedProduct.ext; intro w
      rw [hΨ_eval]
      let v := pvOf w; let γ := γ_w w
      have haux : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (he : w₁ = w₂),
          ψCoord x_rat j w₂ = ideleGroupEquiv K₀ L₀ (diagonalUnitsEmbedding h₀ (b j)) w₂ →
          ψCoord x_rat j w₁ = ideleGroupEquiv K₀ L₀ (diagonalUnitsEmbedding h₀ (b j)) w₁ := by
        intro w₁ w₂ he h; subst he; exact h
      refine haux w (placeAbove h₀ v (V v) (hV v) γ) (hγ_w w) ?_
      apply Units.ext; apply (ι_raw v γ).injective
      rw [hψCoord_eval x_rat j v γ (γ_lift w) (hγ_lift w)]
      change incV (V v) (b_X (a (γ_lift w) (Pi.single j 1))).val.val =
        ι_raw v γ (algebraMap L₀ _ (b j).val)
      rw [hι_alg v γ, ← hgal_eq (γ_lift w) j]
      congr 1
      have h1 := congrArg (fun f : L₀ ≃ₐ[F] L₀ => (f (b j).val : BF F)) (hγ_lift w)
      exact (AlgEquiv.restrictNormal_apply L₀ (γ_lift w) (b j).val).symm.trans h1
    -- Now `x_u := x * x_rat⁻¹` has `Ψ x_u = u ∈ K_L_all`, so `χ' x_u = 1` by `hχ'_open`!
    let x_u : A' := x * x_rat⁻¹
    have hΨ_xu : Ψ x_u = u := by
      rw [map_mul, map_inv, hΨ_xrat, ← hdu, mul_comm d u, mul_inv_cancel_right]
    have hχ_xu : χ' x_u = 1 := by
      apply hN_triv x_u
      · intro v _ m
        have hmul_x := ((hA' x_u.val).mp x_u.property).1 v |>.1
        let φx : Multiplicative (Fin r → ℤ) →* (Ev (V v))ˣ :=
          MonoidHom.mk' (fun t => x_u.val v t.toAdd) (fun t₁ t₂ => hmul_x t₁.toAdd t₂.toAdd)
        have hm : m = ∑ j : Fin r, (m j) • (Pi.single j (1 : ℤ) : Fin r → ℤ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hprod : x_u.val v m = ∏ j : Fin r, (x_u.val v (Pi.single j 1)) ^ (m j) := by
          change φx (Multiplicative.ofAdd m) = _
          conv_lhs => rw [hm]
          rw [ofAdd_sum, map_prod]
          exact Finset.prod_congr rfl fun j _ => by rw [ofAdd_zsmul, map_zpow]; rfl
        rw [hprod]
        have hval_p : (∏ j : Fin r, (x_u.val v (Pi.single j 1)) ^ (m j)).val =
            ∏ j : Fin r, (x_u.val v (Pi.single j 1)).val ^ (m j) := by
          simpa only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val] using
            map_prod (Units.coeHom (Ev (V v))) (fun j => x_u.val v (Pi.single j 1) ^ (m j)) Finset.univ
        rw [hval_p, map_prod]
        apply Finset.prod_eq_one; intro j _
        rw [map_zpow₀]
        have hev := hψCoord_eval x_u j v 1 1 (map_one _)
        rw [map_one] at hev
        change _ = (x_u.val v (Pi.single j 1)).val at hev
        rw [← hev, ← hΨ_eval x_u j, hΨ_xu]
        rw [((hι_data v 1).1 _).mpr ((hu j).1 _), one_zpow]
      · intro v hvU j
        let w₀ := placeAbove h₀ v (V v) (hV v) 1
        have hw0_bad : w₀ ∈ S_bad := by
          rw [Set.Finite.mem_toFinset]
          rintro ⟨v', hv'U, _, hvcomap⟩
          have heq := placeAbove_comap h₀ v (V v) (hV v) 1
          exact hvU (Subtype.ext (heq.symm.trans hvcomap) ▸ hv'U)
        have hev := hψCoord_eval x_u j v 1 1 (map_one _)
        rw [map_one] at hev
        change _ = (x_u.val v (Pi.single j 1)).val at hev
        rw [← hev, ← hΨ_eval x_u j, hΨ_xu]
        have hpv : pvOf w₀ = v := Subtype.ext (placeAbove_comap h₀ v (V v) (hV v) 1)
        have hw0_eq : w₀ = placeAbove h₀ (pvOf w₀) (V (pvOf w₀)) (hV (pvOf w₀)) 1 := by
          have haux : ∀ (v' : PlaceF F) (hv' : v = v'),
              placeAbove h₀ v (V v) (hV v) 1 = placeAbove h₀ v' (V v') (hV v') 1 := by
            intro v' hv'; subst hv'; rfl
          exact haux (pvOf w₀) hpv.symm
        have hmem := hn_bad_mem w₀ hw0_eq _ ((hu j).2 w₀ hw0_bad)
        have haux2 : ∀ (v' : PlaceF F) (hv' : v = v')
            (h1 : w₀ = placeAbove h₀ v' (V v') (hV v') 1)
            (z : w₀.localField),
            ι_raw v' 1 (cast (congrArg (fun p : GlobalFunctionFieldPlace K₀ L₀ => p.localField) h1) z) ∈ N v' →
            ι_raw v 1 z ∈ N v := by
          intro v' hv' h1 z hz; subst hv'; exact hz
        exact haux2 (pvOf w₀) hpv.symm hw0_eq _ hmem
    have hx_eq : x = x_u * x_rat := (inv_mul_cancel_right x x_rat).symm
    rw [hx_eq, map_mul, hχ_xu, hχ'_rat x_rat hxrat_H', mul_one]
  -- Quotient by `M_sub := D_L ⊔ K_L_all` and extend via `extend_char_comm_mod`!
  let M_sub : Subgroup (Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ) := D_L ⊔ K_L_all
  obtain ⟨Φ_all, hΦall_Ψ, hΦall_M⟩ := extend_char_comm_mod Ψ M_sub χ' hker_inj
  -- Extract coordinate characters `χ_L j`!
  let singleL (j : Fin r) : (FunctionFieldAdeleRing K₀ L₀)ˣ →* (Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ) :=
    { toFun := fun x k => if k = j then x else 1
      map_one' := by funext k; by_cases h : k = j <;> simp [h]
      map_mul' := fun a b => by funext k; by_cases h : k = j <;> simp [h] }
  let χ_L : Fin r → (FunctionFieldAdeleRing K₀ L₀)ˣ →* ℂˣ :=
    fun j => Φ_all.comp (singleL j)
  refine ⟨χ_L, ?_, ?_, ?_, ?_⟩
  · -- Locally constant (`K_L_single ≤ (χ_L j).ker`)!
    intro j
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have hnb : (fun z => y⁻¹ * z) ⁻¹' (K_L_single : Set (FunctionFieldAdeleRing K₀ L₀)ˣ) ∈ 𝓝 y :=
      (hKL_single_open.preimage (continuous_const.mul continuous_id)).mem_nhds
        (by change y⁻¹ * y ∈ K_L_single; rw [inv_mul_cancel]; exact K_L_single.one_mem)
    filter_upwards [hnb] with z hz
    have hmem : singleL j (y⁻¹ * z) ∈ M_sub := by
      apply Subgroup.mem_sup_right
      intro k
      by_cases hkj : k = j
      · subst hkj; simpa [singleL] using hz
      · change (if k = j then y⁻¹ * z else 1) ∈ K_L_single
        simp only [hkj, ↓reduceIte]; exact K_L_single.one_mem
    have h1 : χ_L j (y⁻¹ * z) = 1 := hΦall_M _ hmem
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  · -- Principal-trivial!
    intro j b
    apply hΦall_M
    apply Subgroup.mem_sup_left
    intro k
    by_cases hkj : k = j
    · subst hkj; exact ⟨b, by simp [singleL]⟩
    · exact ⟨1, by change (if k = j then _ else 1) = _; simp only [hkj, ↓reduceIte, map_one]⟩
  · -- Unramified on `U_L`!
    intro j w hw u hu
    apply hΦall_M
    apply Subgroup.mem_sup_right
    intro k
    by_cases hkj : k = j
    · subst hkj
      refine ⟨fun w' => ?_, fun w' hw' => ?_⟩
      · change ideleGroupEquiv K₀ L₀ (if k = k then ideleSingle K₀ L₀ w u else 1) w' ∈ localUnits w'
        simp only [↓reduceIte]
        by_cases hww' : w' = w
        · subst hww'; rwa [ideleSingle_apply_self]
        · rw [ideleSingle_apply_ne hww']; exact (localUnits _).one_mem
      · change ideleGroupEquiv K₀ L₀ (if k = k then ideleSingle K₀ L₀ w u else 1) w' ∈ congSubgroup h₀ w' (n_bad w')
        simp only [↓reduceIte]
        have hne : w' ≠ w := fun heq => (hUL_fin.mem_toFinset.mp (heq ▸ hw')) hw
        rw [ideleSingle_apply_ne hne]; exact (congSubgroup h₀ w' (n_bad w')).one_mem
    · change (if k = j then _ else 1) ∈ K_L_single
      simp only [hkj, ↓reduceIte]; exact K_L_single.one_mem
  · -- Uniformizer formula on `v ∈ U \ {v_star}`!
    intro v hvU hvne μ hμ t base ht_base ht0 ht_unif x ⟨hx_ne, hx_v⟩ s_sec hs reps hreps_disj hreps_cov
    rw [← hΦall_Ψ x]
    -- Split `Ψ x = ∏ j, singleL j (Ψ x j)`!
    have hsplit_pi : Ψ x = ∏ j : Fin r, singleL j (Ψ x j) := by
      funext k
      rw [Finset.prod_apply, Finset.prod_eq_single k]
      · simp [singleL]
      · intro j _ hjk; change (if k = j then Ψ x j else 1) = 1; simp only [Ne.symm hjk, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsplit_pi, map_prod]
    change ∏ j : Fin r, χ_L j (Ψ x j) = _
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    -- For fixed `j`, `Ψ x j` is `1` outside `{placeAbove h₀ v (V v) (hV v) δ₀ | δ₀ ∈ reps}`!
    let wOf (δ₀ : L₀ ≃ₐ[F] L₀) : GlobalFunctionFieldPlace K₀ L₀ := placeAbove h₀ v (V v) (hV v) δ₀
    have hwOf_inj : Set.InjOn wOf (reps : Set (L₀ ≃ₐ[F] L₀)) := by
      intro δ₁ h₁ δ₂ h₂ heq
      have h1 : δ₁ * δ₂⁻¹ ∈ TorD.dGal L₀ (V v) := by
        rw [← placeAbove_eq_one_iff p h₀ v (V v) (hV v)]
        have h2 := congrArg (placePullback h₀ δ₂⁻¹) heq
        dsimp only [wOf] at h2
        rw [← placePullback_placeAbove h₀ v (V v) (hV v) δ₁, ← placePullback_placeAbove h₀ v (V v) (hV v) δ₂,
          ← placePullback_mul, ← placePullback_mul, mul_inv_cancel,
          placePullback_placeAbove, placePullback_placeAbove] at h2
        exact h2
      have hprod_eq : (⟨δ₁ * δ₂⁻¹, h1⟩ : TorD.dGal L₀ (V v)).val * δ₂ = (1 : TorD.dGal L₀ (V v)).val * δ₁ := by
        simp
      exact (hreps_disj δ₂ h₂ δ₁ h₁ _ 1 hprod_eq).1.symm
    have hΨ_prod : Ψ x j = ∏ δ₀ ∈ reps, ideleSingle K₀ L₀ (wOf δ₀) (ψCoord x j (wOf δ₀)) := by
      apply (ideleGroupEquiv K₀ L₀).injective
      apply RestrictedProduct.ext; intro w
      rw [hΨ_eval, map_prod]
      let evW : RestrictedProduct (fun u : GlobalFunctionFieldPlace K₀ L₀ => u.localFieldˣ)
          (fun u => (localUnits u : Set u.localFieldˣ)) Filter.cofinite →* w.localFieldˣ :=
        { toFun := fun f => f w, map_one' := rfl, map_mul' := fun _ _ => rfl }
      rw [show (∏ δ₀ ∈ reps, ideleGroupEquiv K₀ L₀ (ideleSingle K₀ L₀ (wOf δ₀) (ψCoord x j (wOf δ₀)))) w =
          ∏ δ₀ ∈ reps, ideleGroupEquiv K₀ L₀ (ideleSingle K₀ L₀ (wOf δ₀) (ψCoord x j (wOf δ₀))) w from
        map_prod evW _ reps]
      by_cases hwv : w.valSubring.comap (algebraMap F L₀) = v.val
      · obtain ⟨δ, hδ⟩ := galois_place_transitive h₀ v (V v) (hV v) w hwv
        obtain ⟨δ₀, hδ₀, γ, rfl⟩ := hreps_cov δ
        have hw_eq : w = wOf δ₀ := by
          rw [hδ]
          have h1 : placeAbove h₀ v (V v) (hV v) γ.val = placeAbove h₀ v (V v) (hV v) 1 :=
            (placeAbove_eq_one_iff p h₀ v (V v) (hV v) γ.val).mpr γ.property
          have h2 := congrArg (placePullback h₀ δ₀) h1
          rw [← placePullback_placeAbove h₀ v (V v) (hV v) γ.val, ← placePullback_mul,
            placePullback_placeAbove, placePullback_placeAbove] at h2
          exact h2
        rw [Finset.prod_eq_single δ₀]
        · rw [hw_eq, ideleSingle_apply_self]
        · intro δ₁ hδ₁ hne
          have hw_ne : w ≠ wOf δ₁ := fun h => hne (hwOf_inj hδ₁ hδ₀ (h.symm.trans hw_eq))
          rw [ideleSingle_apply_ne hw_ne]
        · intro h; exact (h hδ₀).elim
      · have hprod1 : ∏ δ₀ ∈ reps, ideleGroupEquiv K₀ L₀ (ideleSingle K₀ L₀ (wOf δ₀) (ψCoord x j (wOf δ₀))) w = 1 := by
          apply Finset.prod_eq_one; intro δ₀ _
          have hw_ne : w ≠ wOf δ₀ := fun h => hwv (h ▸ placeAbove_comap h₀ v (V v) (hV v) δ₀)
          rw [ideleSingle_apply_ne hw_ne]
        rw [hprod1]
        -- Also `ψCoord x j w = 1` because `pvOf w ≠ v`!
        have hpv_ne : pvOf w ≠ v := fun h => hwv (congrArg Subtype.val h)
        have haux : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (he : w₁ = w₂),
            ψCoord x j w₂ = 1 → ψCoord x j w₁ = 1 := by intro w₁ w₂ he h; subst he; exact h
        refine haux w (placeAbove h₀ (pvOf w) (V (pvOf w)) (hV (pvOf w)) (γ_w w)) (hγ_w w) ?_
        apply Units.ext; apply (ι_raw (pvOf w) (γ_w w)).injective
        rw [hψCoord_eval x j (pvOf w) (γ_w w) (γ_lift w) (hγ_lift w), hx_ne (pvOf w) hpv_ne,
          Units.val_one, map_one]; rfl
    rw [hΨ_prod, map_prod]
    refine Finset.prod_congr rfl fun δ₀ _ => ?_
    -- Show `ψCoord x j (wOf δ₀) = uniformizerAt h₀ (wOf δ₀) ^ (μ (a (s_sec δ₀) e_j)) * u'` for `u' ∈ localUnits`!
    -- Compare valuations via `unramified_decomp_info`: `t` and `ι_raw v δ₀ (uniformizerAt h₀ (wOf δ₀))` have the SAME valuation!
    have hval_unif : Valued.v (R := Ev (V v)) t =
        Valued.v (R := Ev (V v)) (ι_raw v δ₀ (uniformizerAt h₀ (wOf δ₀)).val) := by
      -- Get Frobenius lift `gD` at `v` and apply `unramified_decomp_info`!
      have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
      obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 v
      obtain ⟨s, hs_stab, hs_frob⟩ := hlift (V v) (hV v)
      have hs_dec : s ∈ (V v).decompositionSubgroup F := TorD.preservesVal fun z hz => (hs_stab z).mpr hz
      have hs_frob' : ∀ z : V v, (V v).valuation
          ((⟨s, hs_dec⟩⁻¹ : (V v).decompositionSubgroup F).val z.val -
            z.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1 := by
        intro z
        have h1 := hs_frob (s.symm z.val) (by
          have h2 := hs_stab (s.symm z.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp z.property)
        rw [AlgEquiv.apply_symm_apply] at h1
        change (V v).valuation (s.symm z.val - z.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1
        rw [← Valuation.map_neg, neg_sub]; exact h1
      obtain ⟨⟨π, hπ0, hπ_unif, hπ_ord_w0⟩, _, _⟩ :=
        unramified_decomp_info p h₀ v (V v) (hV v) (hunram_L₀ v hvU) ⟨s, hs_dec⟩ hs_frob'
      -- Both `t` and `t_v := incV (V v) π` satisfy `unif`, hence have the same valuation!
      let t_v := incV (V v) (algebraMap F (BF F) π.val)
      have ht_lt : Valued.v (R := Ev (V v)) t < 1 := (ht_unif t ht_base).mpr ⟨1,
        subset_closure ⟨1, by simp [incV]⟩, by simp, (mul_one t).symm⟩
      have htv_lt : Valued.v (R := Ev (V v)) t_v < 1 := by
        have h1 : t_v ∈ Ov (V v) ∧ (t_v = 0 ∨ t_v⁻¹ ∉ Ov (V v)) := (hπ_unif.2.2 t_v hπ_unif.1).mpr
          ⟨1, subset_closure ⟨1, by simp [incV]⟩, by simp, (mul_one t_v).symm⟩
        rcases h1.2 with h0 | hnot
        · exact (hπ_unif.2.1 h0).elim
        · have hgt : 1 < Valued.v (R := Ev (V v)) t_v⁻¹ := lt_of_not_ge hnot
          rw [map_inv₀] at hgt
          exact (one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hπ_unif.2.1))).mp hgt
      obtain ⟨b₁, _, hb₁_le, htb₁⟩ := (ht_unif t_v hπ_unif.1).mp htv_lt
      obtain ⟨b₂, _, hb₂_le, htvb₂⟩ := (hπ_unif.2.2 t ht_base).mp (⟨ht_lt.le, Or.inr fun hinv => by
        have : Valued.v (R := Ev (V v)) t⁻¹ ≤ 1 := hinv
        rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr ht0))] at this
        exact not_lt_of_ge this ht_lt⟩)
      have htv_eq_t : Valued.v (R := Ev (V v)) t = Valued.v (R := Ev (V v)) t_v :=
        le_antisymm (by rw [htvb₂, map_mul]; exact mul_le_of_le_one_right zero_le hb₂_le)
          (by rw [htb₁, map_mul]; exact mul_le_of_le_one_right zero_le hb₁_le)
      -- Now use `unramified_uniformizer_val_eq` with `ι_v`!
      obtain ⟨ι_v, _, hιv_alg, _, hιv_unit, _⟩ :=
        exists_localEmbed_self hF ((placeEquiv hF).symm v) (V v) (by
          have h1 : ((placeEquiv hF).symm v).valSubring = v.val :=
            congrArg Subtype.val ((placeEquiv hF).apply_symm_apply v)
          rw [h1]; exact hV v)
      have hpeq : placeEquiv hF ((placeEquiv hF).symm v) = v := (placeEquiv hF).apply_symm_apply v
      -- Direct: `ordAt h₀ (wOf δ₀) π = 1` via `unramified_uniformizer_val_eq`!
      have hπ_val_w : Valued.v (R := Ev (V v)) t_v =
          Valued.v (R := Ev (V v)) (ι_raw v δ₀ (uniformizerAt h₀ (wOf δ₀)).val) := by
        -- Compare `ι_raw v δ₀ (algebraMap π) = t_v` and `ordAt h₀ (wOf δ₀) π = 1`!
        let vF := (placeEquiv hF).symm v
        have hV' : (V v).comap (algebraMap F (BF F)) = vF.valSubring := by
          rw [hV v]; exact (congrArg Subtype.val hpeq).symm
        have hι_tr : ∀ γ : L₀ ≃ₐ[F] L₀,
            ∃ ι_γ : (placeAbove h₀ (placeEquiv hF vF) (V v) hV' γ).localField →+* Ev (V v),
              (∀ x : L₀, ι_γ (algebraMap L₀ _ x) = incV (V v) (γ x : BF F)) ∧
              (∀ u : (placeAbove h₀ (placeEquiv hF vF) (V v) hV' γ).localFieldˣ,
                u ∈ localUnits _ → Valued.v (R := Ev (V v)) (ι_γ u.val) = 1) ∧
              Valued.v (R := Ev (V v)) (ι_γ (uniformizerAt h₀ (placeAbove h₀ (placeEquiv hF vF) (V v) hV' γ)).val) =
                Valued.v (R := Ev (V v)) (ι_raw v γ (uniformizerAt h₀ (placeAbove h₀ v (V v) (hV v) γ)).val) := by
          intro γ
          have hw_eq : placeAbove h₀ (placeEquiv hF vF) (V v) hV' γ = placeAbove h₀ v (V v) (hV v) γ :=
            GlobalFunctionFieldPlace.ext_valSubring rfl
          have hgen : ∀ (w₁ w₂ : GlobalFunctionFieldPlace K₀ L₀) (he : w₁ = w₂)
              (f : w₂.localField →+* Ev (V v)),
              (∀ x : L₀, f (algebraMap L₀ w₂.localField x) = incV (V v) (γ x : BF F)) →
              (∀ u : w₂.localFieldˣ, u ∈ localUnits w₂ → Valued.v (R := Ev (V v)) (f u.val) = 1) →
              ∃ g : w₁.localField →+* Ev (V v),
                (∀ x : L₀, g (algebraMap L₀ w₁.localField x) = incV (V v) (γ x : BF F)) ∧
                (∀ u : w₁.localFieldˣ, u ∈ localUnits w₁ → Valued.v (R := Ev (V v)) (g u.val) = 1) ∧
                Valued.v (R := Ev (V v)) (g (uniformizerAt h₀ w₁).val) =
                  Valued.v (R := Ev (V v)) (f (uniformizerAt h₀ w₂).val) := by
            intro w₁ w₂ he f hf1 hf2; subst he; exact ⟨f, hf1, hf2, rfl⟩
          exact hgen _ _ hw_eq (ι_raw v γ) (hι_alg v γ) (fun u hu => ((hι_data v γ).1 u).mpr hu)
        choose ι_tr hιtr_alg hιtr_unit hιtr_val using hι_tr
        have heq_unif := unramified_uniformizer_val_eq p hF L₀ h₀ vF (V v) hV' (hunram_L₀ v hvU)
          ι_v hιv_alg hιv_unit ι_tr hιtr_alg hιtr_unit δ₀
        have heq_1 := unramified_uniformizer_val_eq p hF L₀ h₀ vF (V v) hV' (hunram_L₀ v hvU)
          ι_v hιv_alg hιv_unit ι_tr hιtr_alg hιtr_unit 1
        rw [hιtr_val δ₀] at heq_unif
        rw [hιtr_val 1] at heq_1
        -- And `Valued.v t_v = Valued.v (ι_raw v 1 ϖ_{w₀})` since `ordAt h₀ (wOf 1) π = 1`!
        let π_w0 : (wOf 1).localFieldˣ := Units.map (algebraMap L₀ (wOf 1).localField).toMonoidHom
          (Units.map (algebraMap F L₀).toMonoidHom (Units.mk0 π.val hπ0))
        have hrat : π_w0 * (uniformizerAt h₀ (wOf 1))⁻¹ ∈ localUnits (wOf 1) := by
          rw [← ordAt_eq_zero_iff h₀ (wOf 1), ordAt_mul, ordAt_inv_eq h₀ (wOf 1), hπ_ord_w0, ordAt_uniformizerAt, add_neg_cancel]
        have hv1 := ((hι_data v 1).1 _).mpr hrat
        rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, map_mul, map_inv₀] at hv1
        have htv_eq_w0 : Valued.v (R := Ev (V v)) t_v = Valued.v (R := Ev (V v)) (ι_raw v 1 (uniformizerAt h₀ (wOf 1)).val) := by
          have h1 := eq_of_mul_inv_eq_one hv1
          have hπ_img : ι_raw v 1 π_w0.val = t_v := by
            change ι_raw v 1 (algebraMap L₀ (wOf 1).localField (algebraMap F L₀ π.val)) = _
            rw [hι_alg v 1, AlgEquiv.one_apply]; rfl
          rwa [hπ_img] at h1
        rw [htv_eq_w0, heq_1, ← heq_unif]
      exact htv_eq_t.trans hπ_val_w
    let k_exp : ℤ := μ (a (s_sec δ₀) (Pi.single j 1))
    let u' : (wOf δ₀).localFieldˣ := (uniformizerAt h₀ (wOf δ₀) ^ k_exp)⁻¹ * ψCoord x j (wOf δ₀)
    have hu'_unit : u' ∈ localUnits (wOf δ₀) := by
      rw [← (hι_data v δ₀).1]
      dsimp only [u', wOf]
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
        map_mul, map_inv₀, map_zpow₀, map_mul, map_inv₀, map_zpow₀,
        hψCoord_eval x j v δ₀ (s_sec δ₀) (hs δ₀), hx_v, map_zpow₀, hval_unif]
      exact inv_mul_cancel₀ (zpow_ne_zero _ ((map_ne_zero _).mpr ((map_ne_zero _).mpr (uniformizerAt h₀ (wOf δ₀)).ne_zero)))
    have hsplit_u : ψCoord x j (wOf δ₀) = uniformizerAt h₀ (wOf δ₀) ^ k_exp * u' := by simp [u']
    have hw_in_UL : wOf δ₀ ∈ U_L := ⟨v, hvU, hvne, placeAbove_comap h₀ v (V v) (hV v) δ₀⟩
    have hunram_u' : χ_L j (ideleSingle K₀ L₀ (wOf δ₀) u') = 1 := by
      apply hΦall_M
      apply Subgroup.mem_sup_right
      intro k
      by_cases hkj : k = j
      · subst hkj
        refine ⟨fun w' => ?_, fun w' hw' => ?_⟩
        · change ideleGroupEquiv K₀ L₀ (if k = k then ideleSingle K₀ L₀ (wOf δ₀) u' else 1) w' ∈ localUnits w'
          simp only [↓reduceIte]
          by_cases hww' : w' = wOf δ₀
          · subst hww'; rwa [ideleSingle_apply_self]
          · rw [ideleSingle_apply_ne hww']; exact (localUnits _).one_mem
        · change ideleGroupEquiv K₀ L₀ (if k = k then ideleSingle K₀ L₀ (wOf δ₀) u' else 1) w' ∈ congSubgroup h₀ w' (n_bad w')
          simp only [↓reduceIte]
          have hne : w' ≠ wOf δ₀ := fun heq => (hUL_fin.mem_toFinset.mp (heq ▸ hw')) hw_in_UL
          rw [ideleSingle_apply_ne hne]; exact (congSubgroup h₀ w' (n_bad w')).one_mem
      · change (if k = j then _ else 1) ∈ K_L_single
        simp only [hkj, ↓reduceIte]; exact K_L_single.one_mem
    rw [hsplit_u, map_mul, map_zpow, map_mul, map_zpow, hunram_u', mul_one]

end AdelicExtension

end
end TorusMatrixReduction
