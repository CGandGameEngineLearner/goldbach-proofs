import Conjectures.Liuxiv.FrobeniusCosetSemisimplicity
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley

/-!
# Regular coefficients and Jordan decomposition

Liu, 2612.0205v2, pp. 8–9 (Set-up 2.1(5)), pp. 15–16 and p. 391.
Pulling coefficients back along the powers of one element converts its
action into the shift on sequences. This allows a test for both Jordan
properties without any faithfulness assumption on the representations.
-/

open Module Module.End Liuxiv.LGroupHomomorphism SemidirectProduct

namespace Liuxiv.RegularRepresentationJordan

variable {K G V U : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

def coefficientAlgebra (R : G →* Module.End K V) : Subalgebra K (G → K) :=
  Algebra.adjoin K {a | ∃ (v : V) (l : Module.Dual K V),
    a = (fun g => l (R g v)) ∨ a = (fun g => l (R (g⁻¹) v))}

def RegularOver (R : G →* Module.End K V) (S : G →* Module.End K U) : Prop :=
  ∀ (u : U) (l : Module.Dual K U), (fun g => l (S g u)) ∈ coefficientAlgebra R

noncomputable def matrixVariable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (R : G →* Module.End K V)
    (g : G) (x : Bool × ι × ι) : K :=
  LinearMap.toMatrix b b (R (if x.1 then g else g⁻¹)) x.2.1 x.2.2

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Group G] in
private theorem coefficients_iff (b : Basis ι K V) (F : G → End K V)
    (A : Subalgebra K (G → K)) :
    (∀ (v : V) (l : Dual K V), (fun g => l (F g v)) ∈ A) ↔
    ∀ i j, (fun g => LinearMap.toMatrix b b (F g) i j) ∈ A := by
  constructor
  · intro h i j
    simpa only [LinearMap.toMatrix_apply, Basis.coord_apply] using h (b j) (b.coord i)
  intro h v l
  have hcol (j : ι) : (fun g => l (F g (b j))) ∈ A := by
    have he : (fun g => l (F g (b j))) =
        ∑ i, l (b i) • (fun g => LinearMap.toMatrix b b (F g) i j) := by
      funext g
      conv_lhs => rw [← b.sum_repr (F g (b j))]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.toMatrix_apply, mul_comm]
    rw [he]
    exact A.sum_mem fun i _ => A.smul_mem (h i j) _
  have he : (fun g => l (F g v)) = ∑ j, b.repr v j • (fun g => l (F g (b j))) := by
    funext g
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  rw [he]
  exact A.sum_mem fun j _ => A.smul_mem (hcol j) _

private theorem adjoin_entries (b : Basis ι K V) (R : G →* End K V) :
    coefficientAlgebra R = Algebra.adjoin K
      (Set.range (fun i g => matrixVariable b R g i)) := by
  let A := Algebra.adjoin K (Set.range (fun i g => matrixVariable b R g i))
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨v, l, rfl | rfl⟩
    · apply (coefficients_iff b R A).mpr _ v l
      exact fun i j => Algebra.subset_adjoin ⟨(true, i, j), rfl⟩
    · apply (coefficients_iff b (fun g => R g⁻¹) A).mpr _ v l
      exact fun i j => Algebra.subset_adjoin ⟨(false, i, j), rfl⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨t, i, j⟩, rfl⟩
    apply Algebra.subset_adjoin
    refine ⟨b j, b.coord i, ?_⟩
    cases t
    · right; simp only [matrixVariable, Bool.false_eq_true, ↓reduceIte,
        LinearMap.toMatrix_apply, Basis.coord_apply]
    · left; simp only [matrixVariable, ↓reduceIte, LinearMap.toMatrix_apply, Basis.coord_apply]

omit [Group G] in
private theorem aeval_at {α : Type*} (x : α → G → K) (g : G) (Q : MvPolynomial α K) :
    MvPolynomial.aeval x Q g = MvPolynomial.eval (fun i => x i g) Q := by
  have he : (Pi.evalAlgHom K (fun _ : G => K) g).comp (MvPolynomial.aeval x) =
      MvPolynomial.aeval (R := K) (fun i => x i g) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  rw [← MvPolynomial.aeval_eq_eval, ← he]
  rfl

end Coordinates

theorem regularOver_iff_matrix
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis ι K V) (e : Module.Basis κ K U)
    (R : G →* Module.End K V) (S : G →* Module.End K U) :
    RegularOver R S ↔
      ∀ i j : κ, ∃ Q : MvPolynomial (Bool × ι × ι) K,
        ∀ g : G, LinearMap.toMatrix e e (S g) i j =
          MvPolynomial.eval (matrixVariable b R g) Q := by
  change (∀ (u : U) (l : Dual K U), (fun g => l (S g u)) ∈ coefficientAlgebra R) ↔ _
  rw [coefficients_iff e S, adjoin_entries b, Algebra.adjoin_range_eq_range_aeval]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [AlgHom.mem_range]
  apply exists_congr
  intro Q
  rw [funext_iff]
  exact forall_congr' fun g => by rw [aeval_at]; exact eq_comm


section Sequences

/-- Translation by one on scalar sequences. -/
private def shift (K : Type*) [Field K] : End K (ℕ → K) where
  toFun a n := a (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def modes (K : Type*) [Field K] : Submodule K (ℕ → K) :=
  ⨆ μ : K, (shift K).eigenspace μ

private theorem mode_mem {μ : K} {a : ℕ → K} (h : shift K a = μ • a) :
    a ∈ modes K :=
  (le_iSup (fun c => (shift K).eigenspace c) μ : (shift K).eigenspace μ ≤ modes K)
    (mem_eigenspace_iff.mpr h)

/-- Products of exponential sequences multiply the two eigenvalues. -/
private theorem modes_mul {a b : ℕ → K} (ha : a ∈ modes K) (hb : b ∈ modes K) :
    a * b ∈ modes K := by
  refine Submodule.iSup_induction (fun μ => (shift K).eigenspace μ)
    (motive := fun x => x * b ∈ modes K) ha ?_ (by simp)
    (fun x y hx hy => by rw [add_mul]; exact (modes K).add_mem hx hy)
  intro μ x hx
  refine Submodule.iSup_induction (fun ν => (shift K).eigenspace ν)
    (motive := fun y => x * y ∈ modes K) hb ?_ (by simp)
    (fun y z hy hz => by rw [mul_add]; exact (modes K).add_mem hy hz)
  intro ν y hy
  apply mode_mem (μ := μ * ν)
  change shift K x * shift K y = _
  rw [mem_eigenspace_iff.mp hx, mem_eigenspace_iff.mp hy]
  funext i
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- Difference sequences are killed after finitely many forward differences.
There is no common bound on the number of differences at this stage. -/
private abbrev differences (K : Type*) [Field K] : Submodule K (ℕ → K) :=
  (shift K).maxGenEigenspace 1

private theorem difference_iff (a : ℕ → K) :
    a ∈ differences K ↔ ∃ m : ℕ, ((shift K - 1) ^ m) a = 0 := by
  simp only [differences, mem_maxGenEigenspace, one_smul]

private theorem of_difference {a : ℕ → K} (h : (shift K - 1) a ∈ differences K) :
    a ∈ differences K := by
  obtain ⟨m, hm⟩ := (difference_iff _).mp h
  exact (difference_iff _).mpr ⟨m + 1, by rw [pow_succ, mul_apply_eq_comp, hm]⟩

private theorem differences_mul_aux (m n : ℕ) (a b : ℕ → K)
    (ha : ((shift K - 1) ^ m) a = 0) (hb : ((shift K - 1) ^ n) b = 0) :
    a * b ∈ differences K := by
  induction m generalizing a n b with
  | zero =>
    simp only [pow_zero, one_apply_eq_self] at ha
    simp [ha]
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp] at ha
    induction n generalizing b with
    | zero =>
      simp only [pow_zero, one_apply_eq_self] at hb
      simp [hb]
    | succ n jh =>
      have hb' := hb
      rw [pow_succ, mul_apply_eq_comp] at hb'
      apply of_difference
      -- Δ(ab) = Δa b + a Δb + Δa Δb.
      have he : (shift K - 1) (a * b) =
          (shift K - 1) a * b + a * (shift K - 1) b +
            (shift K - 1) a * (shift K - 1) b := by
        change shift K a * shift K b - a * b =
          (shift K a - a) * b + a * (shift K b - b) + (shift K a - a) * (shift K b - b)
        rw [sub_mul, mul_sub, sub_mul, mul_sub, mul_sub]
        abel
      rw [he]
      exact (differences K).add_mem
        ((differences K).add_mem (ih (n + 1) _ b ha hb) (jh _ hb')) (ih n _ _ ha hb')

private theorem differences_mul {a b : ℕ → K} (ha : a ∈ differences K) (hb : b ∈ differences K) :
    a * b ∈ differences K := by
  obtain ⟨m, hm⟩ := (difference_iff _).mp ha
  obtain ⟨n, hn⟩ := (difference_iff _).mp hb
  exact differences_mul_aux m n a b hm hn

/-- A generalized eigenvector in the sum of ordinary eigenspaces has no
component away from its own eigenvalue. The ambient space can be infinite. -/
private theorem mode_pure {a : ℕ → K} {μ : K} (ha : a ∈ modes K)
    (hg : a ∈ (shift K).maxGenEigenspace μ) : a ∈ (shift K).eigenspace μ := by
  let T := shift K
  let B := ⨆ c ∈ ({μ}ᶜ : Set K), T.maxGenEigenspace c
  have hd : Disjoint (T.maxGenEigenspace μ) B :=
    T.independent_maxGenEigenspace.disjoint_biSup (by simp)
  have hle : modes K ≤ T.eigenspace μ ⊔ B := by
    refine iSup_le fun c => ?_
    by_cases hc : c = μ
    · subst c; exact le_sup_left
    · have hc' : c ∈ ({μ}ᶜ : Set K) := hc
      exact le_sup_of_le_right (eigenspace_le_maxGenEigenspace.trans
        (le_iSup₂_of_le c hc' le_rfl))
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (hle ha)
  have hy' : y ∈ T.maxGenEigenspace μ := by
    simpa only [add_sub_cancel_left] using
      (T.maxGenEigenspace μ).sub_mem hg (eigenspace_le_maxGenEigenspace hx)
  have h0 : y = 0 := (Submodule.disjoint_def.mp hd) y hy' hy
  rwa [h0, add_zero]

end Sequences


section Restriction

/-- Matrix coefficients of the powers of g, as a linear family in v. -/
private def samples (R : G →* End K V) (g : G) (l : Dual K V) : V →ₗ[K] (ℕ → K) where
  toFun v n := l (R (g ^ n) v)
  map_add' v w := by funext n; simp
  map_smul' c v := by funext n; simp

private theorem samples_shift (R : G →* End K V) (g : G) (l : Dual K V) :
    (shift K).comp (samples R g l) = (samples R g l).comp (R g) := by
  apply LinearMap.ext
  intro x
  funext n
  change l (R (g ^ (n + 1)) x) = l (R (g ^ n) (R g x))
  rw [pow_succ, map_mul, mul_apply_eq_comp]

private theorem samples_gen (R : G →* End K V) (g : G) (l : Dual K V)
    {v : V} {μ : K} (hv : v ∈ (R g).maxGenEigenspace μ) :
    samples R g l v ∈ (shift K).maxGenEigenspace μ :=
  mapsTo_genEigenspace_of_comp _ (samples_shift R g l) μ ⊤ hv

private theorem samples_mode (R : G →* End K V) (g : G) (l : Dual K V)
    {v : V} {μ : K} (hv : R g v = μ • v) : samples R g l v ∈ modes K := by
  apply mode_mem (μ := μ)
  have h := LinearMap.congr_fun (samples_shift R g l) v
  simpa only [LinearMap.comp_apply, hv, map_smul] using h

/-- An eigenvector for g gives modes for both g and its inverse. -/
private theorem inverse_eigen (R : G →* End K V) (g : G)
    {v : V} {μ : K} (hv : R g v = μ • v) : R g⁻¹ v = μ⁻¹ • v := by
  have h : μ • R g⁻¹ v = v := by
    rw [← map_smul, ← hv, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self]
  by_cases hm : μ = 0
  · rw [hm, zero_smul] at h
    rw [← h, map_zero, smul_zero]
  · exact (inv_smul_eq_iff₀ hm).mpr h.symm |>.symm

private theorem semisimple_samples [IsAlgClosed K] [FiniteDimensional K V]
    (R : G →* End K V) (g : G) (h : (R g).IsSemisimple) (v : V) (l : Dual K V) :
    samples R g l v ∈ modes K ∧ samples R g⁻¹ l v ∈ modes K := by
  have hv : v ∈ ⨆ μ, (R g).eigenspace μ := by rw [h.iSup_eigenspace_eq_top]; trivial
  refine Submodule.iSup_induction (fun c => (R g).eigenspace c)
    (motive := fun x => samples R g l x ∈ modes K ∧ samples R g⁻¹ l x ∈ modes K) hv ?_ ?_ ?_
  · intro μ x hx
    have he := mem_eigenspace_iff.mp hx
    exact ⟨samples_mode R g l he, samples_mode R g⁻¹ l (inverse_eigen R g he)⟩
  · simp
  · intro x y hx hy
    rw [map_add, map_add]
    exact ⟨(modes K).add_mem hx.1 hy.1, (modes K).add_mem hx.2 hy.2⟩

private theorem inverse_unipotent (R : G →* End K V) (g : G) (h : IsNilpotent (R g - 1)) :
    IsNilpotent (R g⁻¹ - 1) := by
  have hc : Commute (R g⁻¹) (R g) := by
    show R g⁻¹ * R g = R g * R g⁻¹
    rw [← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel]
  have h' := ((hc.sub_right (Commute.one_right _)).isNilpotent_mul_left h).neg
  rwa [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub] at h'

private theorem unipotent_samples (R : G →* End K V) (g : G)
    (h : IsNilpotent (R g - 1)) (v : V) (l : Dual K V) :
    samples R g l v ∈ differences K := by
  obtain ⟨n, hn⟩ := h
  apply samples_gen
  exact ((R g).mem_maxGenEigenspace 1 v).mpr ⟨n, by rw [one_smul, hn]; rfl⟩

/-- The pullback of a regular coefficient is in any subspace which contains
all the generating sequences and constants and is closed under multiplication. -/
private theorem restrict_adjoin (R : G →* End K V) (g : G) (P : Submodule K (ℕ → K))
    (hc : ∀ c : K, (fun _ => c) ∈ P)
    (hm : ∀ {a b}, a ∈ P → b ∈ P → a * b ∈ P)
    (hs : ∀ (v : V) (l : Dual K V), samples R g l v ∈ P ∧ samples R g⁻¹ l v ∈ P)
    {x : G → K} (hx : x ∈ coefficientAlgebra R) : (fun n : ℕ => x (g ^ n)) ∈ P := by
  unfold coefficientAlgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨v, l, rfl | rfl⟩ := ha
    · exact (hs v l).1
    · simp only [← inv_pow]
      exact (hs v l).2
  | algebraMap c => exact hc c
  | add _ _ _ _ ha hb => exact P.add_mem ha hb
  | mul _ _ _ _ ha hb => exact hm ha hb

end Restriction


section Detection

/-- The semisimple part is characterized by its action on the generalized
eigenspaces. We use this both with D = T and with D = 1. -/
private theorem detect_part [CharZero K] [IsAlgClosed K] [FiniteDimensional K U]
    (T D : End K U) (hd : ∀ μ : K, ∀ u ∈ T.maxGenEigenspace μ, D u = μ • u) :
    D.IsSemisimple ∧ IsNilpotent (T - D) := by
  obtain ⟨n, _, s, hs, hn, hss, he⟩ := exists_isNilpotent_isSemisimple (f := T)
  have hc : Commute T s := Algebra.commute_of_mem_adjoin_self hs
  have hn' : IsNilpotent (T - s) := by rw [he, add_sub_cancel_right]; exact hn
  have hds : D = s := by
    apply LinearMap.ext
    intro u
    have hu : u ∈ ⨆ μ, T.maxGenEigenspace μ := by
      rw [iSup_maxGenEigenspace_eq_top]; trivial
    refine Submodule.iSup_induction T.maxGenEigenspace (motive := fun x => D x = s x)
      hu ?_ (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    intro μ x hx
    exact (hd μ x hx).trans
      (apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil
        (k := ⊤) hx hc hss.isFinitelySemisimple hn').symm
  rw [hds]
  exact ⟨hss, hn'⟩

private theorem detect_semisimple [CharZero K] [IsAlgClosed K] [FiniteDimensional K U]
    (S : G →* End K U) (g : G)
    (hs : ∀ (u : U) (l : Dual K U), samples S g l u ∈ modes K) :
    (S g).IsSemisimple := by
  suffices h : ∀ μ : K, ∀ u ∈ (S g).maxGenEigenspace μ, S g u = μ • u from
    (detect_part (S g) (S g) h).1
  intro μ u hu
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  have he := mem_eigenspace_iff.mp (mode_pure (hs u l) (samples_gen S g l hu))
  have h0 : l (S (g ^ (0 + 1 : ℕ)) u) = μ • l (S (g ^ (0 : ℕ)) u) := congrFun he 0
  rw [map_sub, map_smul, sub_eq_zero]
  simpa only [zero_add, pow_one, pow_zero, map_one, one_apply_eq_self] using h0

private theorem detect_unipotent [CharZero K] [IsAlgClosed K] [FiniteDimensional K U]
    (S : G →* End K U) (g : G)
    (hs : ∀ (u : U) (l : Dual K U), samples S g l u ∈ differences K) :
    IsNilpotent (S g - 1) := by
  suffices h : ∀ μ : K, ∀ u ∈ (S g).maxGenEigenspace μ, (1 : End K U) u = μ • u from
    (detect_part (S g) 1 h).2
  intro μ u hu
  by_cases he : μ = 1
  · rw [he, one_smul, one_apply_eq_self]
  have h0 : u = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro l
    have hd := (shift K).disjoint_genEigenspace he ⊤ ⊤
    have hz : samples S g l u = 0 :=
      Submodule.disjoint_def.mp hd _ (samples_gen S g l hu) (hs u l)
    have hl : l (S (g ^ (0 : ℕ)) u) = 0 := congrFun hz 0
    simpa only [pow_zero, map_one, one_apply_eq_self] using hl
  rw [h0, map_zero, smul_zero]

end Detection

theorem jordan_transport [CharZero K] [IsAlgClosed K]
    [FiniteDimensional K V] [FiniteDimensional K U]
    (R : G →* Module.End K V) (S : G →* Module.End K U)
    (h : RegularOver R S) (g : G) :
    ((R g).IsSemisimple → (S g).IsSemisimple) ∧
    (IsNilpotent (R g - 1) → IsNilpotent (S g - 1)) := by
  constructor
  · intro hsemi
    apply detect_semisimple S g
    intro u l
    refine restrict_adjoin R g (modes K) ?_ (fun ha hb => modes_mul ha hb)
      (semisimple_samples R g hsemi) (h u l)
    intro c
    apply mode_mem (μ := 1)
    rw [one_smul]
    rfl
  · intro hunip
    apply detect_unipotent S g
    intro u l
    refine restrict_adjoin R g (differences K) ?_ (fun ha hb => differences_mul ha hb)
      (fun v r => ⟨unipotent_samples R g hunip v r,
        unipotent_samples R g⁻¹ (inverse_unipotent R g hunip) v r⟩) (h u l)
    intro c
    apply eigenspace_le_maxGenEigenspace
    rw [mem_eigenspace_iff, one_smul]
    rfl

theorem frobenius_transport [CharZero K] [IsAlgClosed K]
    [FiniteDimensional K V] [FiniteDimensional K U]
    {W Δ H : Type*} [Group W] [Group Δ] [Finite Δ] [Group H]
    (p : W →* Δ) (σ : Δ →* MulAut G) (τ : Δ →* MulAut H)
    (d : WeilCocycleData (σ.comp p) (τ.comp p))
    (R : (G ⋊[σ] Δ) →* Module.End K V)
    (S : (H ⋊[τ] Δ) →* Module.End K U)
    (h : RegularOver (R.comp (inl : G →* (G ⋊[σ] Δ)))
      (S.comp ((inl : H →* (H ⋊[τ] Δ)).comp d.f)))
    (ha : ∀ w : W, (S ⟨d.a w, p w⟩).IsSemisimple) :
    (∀ (g : G) (w : W), (R ⟨g, p w⟩).IsSemisimple →
      (S ⟨cosetMap d w g, p w⟩).IsSemisimple) ∧
    (∀ g : G, IsNilpotent (R (inl g) - 1) →
      IsNilpotent (S (inl (d.f g)) - 1)) := by
  have ht := jordan_transport (R.comp (inl : G →* G ⋊[σ] Δ))
    (S.comp ((inl : H →* H ⋊[τ] Δ).comp d.f)) h
  exact ⟨fun g w hg => FrobeniusCosetSemisimplicity.coset_semisimple p σ τ d R S g w
    (fun x => (ht x).1) hg (ha w), fun g => (ht g).2⟩

end Liuxiv.RegularRepresentationJordan
