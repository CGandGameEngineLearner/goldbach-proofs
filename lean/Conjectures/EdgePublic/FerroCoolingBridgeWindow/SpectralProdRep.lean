import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralRep

/-
Direct-product irrep decomposition and eigenvalue counting for
FerroCoolingBridgeWindow.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Matrix
open scoped Classical ComplexOrder

namespace URep

variable {G : Type*} [Group G]

/-- Kronecker tensor product of two unitary matrix representations. -/
abbrev prodRep {G₁ G₂ : Type*} [Group G₁] [Group G₂] (ρ₁ : URep G₁) (ρ₂ : URep G₂) :
    URep (G₁ × G₂) :=
  let e : Fin (ρ₁.dim * ρ₂.dim) ≃ Fin ρ₁.dim × Fin ρ₂.dim := finProdFinEquiv.symm
  { dim := ρ₁.dim * ρ₂.dim
    dim_pos := Nat.mul_pos ρ₁.dim_pos ρ₂.dim_pos
    mat := fun g => Matrix.of fun i j =>
      ρ₁.mat g.1 (e i).1 (e j).1 * ρ₂.mat g.2 (e i).2 (e j).2
    map_one := by
      ext i j
      simp only [Matrix.of_apply, Prod.fst_one, Prod.snd_one, ρ₁.map_one, ρ₂.map_one,
        Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : e i ≠ e j := fun h => hij (e.injective h)
        by_cases h1 : (e i).1 = (e j).1
        · have h2 : (e i).2 ≠ (e j).2 := fun h => hne (Prod.ext h1 h)
          simp [hij, h1, h2]
        · simp [hij, h1]
    map_mul := fun g h => by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Prod.fst_mul, Prod.snd_mul,
        ρ₁.map_mul, ρ₂.map_mul]
      rw [Fintype.sum_equiv e _ (fun p : Fin ρ₁.dim × Fin ρ₂.dim =>
        (ρ₁.mat g.1 (e i).1 p.1 * ρ₂.mat g.2 (e i).2 p.2) *
        (ρ₁.mat h.1 p.1 (e j).1 * ρ₂.mat h.2 p.2 (e j).2)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    unitary := fun g => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Fintype.sum_equiv e _ (fun p : Fin ρ₁.dim × Fin ρ₂.dim =>
        star (ρ₁.mat g.1 p.1 (e i).1 * ρ₂.mat g.2 p.2 (e i).2) *
        (ρ₁.mat g.1 p.1 (e j).1 * ρ₂.mat g.2 p.2 (e j).2)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hfac : ∀ a : Fin ρ₁.dim,
          ∑ b : Fin ρ₂.dim, star (ρ₁.mat g.1 a (e i).1 * ρ₂.mat g.2 b (e i).2) *
            (ρ₁.mat g.1 a (e j).1 * ρ₂.mat g.2 b (e j).2) =
          (star (ρ₁.mat g.1 a (e i).1) * ρ₁.mat g.1 a (e j).1) *
            ∑ b : Fin ρ₂.dim, star (ρ₂.mat g.2 b (e i).2) * ρ₂.mat g.2 b (e j).2 := fun a => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by rw [star_mul']; ring
      simp_rw [hfac, ← Finset.sum_mul]
      have h1 : ∑ a : Fin ρ₁.dim, star (ρ₁.mat g.1 a (e i).1) * ρ₁.mat g.1 a (e j).1 =
          if (e i).1 = (e j).1 then 1 else 0 := by
        have hu := congrArg (fun M : Matrix (Fin ρ₁.dim) (Fin ρ₁.dim) ℂ => M (e i).1 (e j).1) (ρ₁.unitary g.1)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      have h2 : ∑ b : Fin ρ₂.dim, star (ρ₂.mat g.2 b (e i).2) * ρ₂.mat g.2 b (e j).2 =
          if (e i).2 = (e j).2 then 1 else 0 := by
        have hu := congrArg (fun M : Matrix (Fin ρ₂.dim) (Fin ρ₂.dim) ℂ => M (e i).2 (e j).2) (ρ₂.unitary g.2)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      rw [h1, h2]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : e i ≠ e j := fun h => hij (e.injective h)
        by_cases hc1 : (e i).1 = (e j).1
        · have hc2 : (e i).2 ≠ (e j).2 := fun h => hne (Prod.ext hc1 h)
          simp [hij, hc1, hc2]
        · simp [hij, hc1] }

/-- Every irrep of `G₁ × G₂` is unitarily equivalent to `prodRep η₁ η₂` for irreps `η₁, η₂`. -/
theorem irrep_prod_decomp {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {σ : URep (G₁ × G₂)} (hirr : IsIrred σ) :
    ∃ (η₁ : URep G₁) (η₂ : URep G₂), IsIrred η₁ ∧ IsIrred η₂ ∧ EquivRep σ (prodRep η₁ η₂) := by
  let inc₁ : G₁ →* G₁ × G₂ := MonoidHom.inl G₁ G₂
  let σ₁ : URep G₁ := σ.comap inc₁
  let D : IsoDecomp σ₁ := Classical.choice (exists_isoDecomp σ₁)
  have hproj_comm : ∀ (k : Fin D.len) (g : G₁ × G₂),
      D.proj k * σ.mat g = σ.mat g * D.proj k := by
    intro k g
    have h2 : D.proj k * σ.mat (1, g.2) = σ.mat (1, g.2) * D.proj k := by
      have hcomm1 : ∀ g₁ : G₁, σ.mat (1, g.2) * σ₁.mat g₁ = σ₁.mat g₁ * σ.mat (1, g.2) := fun g₁ => by
        change σ.mat (1, g.2) * σ.mat (g₁, 1) = σ.mat (g₁, 1) * σ.mat (1, g.2)
        rw [← σ.map_mul, ← σ.map_mul]; simp
      have hzero : ∀ (k₂ : Fin D.len), k₂ ≠ k → ∀ a b,
          (D.embed k a)ᴴ * σ.mat (1, g.2) * D.embed k₂ b = 0 := by
        intro k₂ hne a b
        refine schur_hom_zero (D.irred k₂) (D.irred k) (fun h => D.distinct k k₂ hne.symm h.symm) _ ?_
        intro g₁
        have hstar : (D.embed k a)ᴴ * σ₁.mat g₁ = (D.irrep k).mat g₁ * (D.embed k a)ᴴ := by
          have h1 := congrArg Matrix.conjTranspose (D.intertwine k a g₁⁻¹)
          simpa [σ₁.mat_inv, (D.irrep k).mat_inv, Matrix.conjTranspose_mul] using h1
        rw [Matrix.mul_assoc, ← D.intertwine k₂ b g₁]
        calc (D.embed k a)ᴴ * σ.mat (1, g.2) * (σ₁.mat g₁ * D.embed k₂ b)
            = (D.embed k a)ᴴ * (σ.mat (1, g.2) * σ₁.mat g₁) * D.embed k₂ b := by simp only [Matrix.mul_assoc]
          _ = (D.embed k a)ᴴ * (σ₁.mat g₁ * σ.mat (1, g.2)) * D.embed k₂ b := by rw [hcomm1 g₁]
          _ = ((D.embed k a)ᴴ * σ₁.mat g₁) * σ.mat (1, g.2) * D.embed k₂ b := by simp only [Matrix.mul_assoc]
          _ = (D.irrep k).mat g₁ * ((D.embed k a)ᴴ * σ.mat (1, g.2) * D.embed k₂ b) := by
                rw [hstar]; simp only [Matrix.mul_assoc]
      have hzero' : ∀ (k₁ : Fin D.len), k₁ ≠ k → ∀ a b,
          (D.embed k₁ a)ᴴ * σ.mat (1, g.2) * D.embed k b = 0 := by
        intro k₁ hne a b
        refine schur_hom_zero (D.irred k) (D.irred k₁) (fun h => D.distinct k₁ k hne h.symm) _ ?_
        intro g₁
        have hstar : (D.embed k₁ a)ᴴ * σ₁.mat g₁ = (D.irrep k₁).mat g₁ * (D.embed k₁ a)ᴴ := by
          have h1 := congrArg Matrix.conjTranspose (D.intertwine k₁ a g₁⁻¹)
          simpa [σ₁.mat_inv, (D.irrep k₁).mat_inv, Matrix.conjTranspose_mul] using h1
        rw [Matrix.mul_assoc, ← D.intertwine k b g₁]
        calc (D.embed k₁ a)ᴴ * σ.mat (1, g.2) * (σ₁.mat g₁ * D.embed k b)
            = (D.embed k₁ a)ᴴ * (σ.mat (1, g.2) * σ₁.mat g₁) * D.embed k b := by simp only [Matrix.mul_assoc]
          _ = (D.embed k₁ a)ᴴ * (σ₁.mat g₁ * σ.mat (1, g.2)) * D.embed k b := by rw [hcomm1 g₁]
          _ = ((D.embed k₁ a)ᴴ * σ₁.mat g₁) * σ.mat (1, g.2) * D.embed k b := by simp only [Matrix.mul_assoc]
          _ = (D.irrep k₁).mat g₁ * ((D.embed k₁ a)ᴴ * σ.mat (1, g.2) * D.embed k b) := by
                rw [hstar]; simp only [Matrix.mul_assoc]
      have hleft : D.proj k * σ.mat (1, g.2) = D.proj k * σ.mat (1, g.2) * D.proj k := by
        calc D.proj k * σ.mat (1, g.2)
            = D.proj k * σ.mat (1, g.2) * 1 := (Matrix.mul_one _).symm
          _ = D.proj k * σ.mat (1, g.2) * ∑ k₂ : Fin D.len, D.proj k₂ := by rw [D.sum_proj]
          _ = ∑ k₂ : Fin D.len, D.proj k * σ.mat (1, g.2) * D.proj k₂ := by rw [Finset.mul_sum]
          _ = D.proj k * σ.mat (1, g.2) * D.proj k := by
                rw [Finset.sum_eq_single k]
                · intro k₂ _ hne
                  unfold IsoDecomp.proj
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_eq_zero fun a _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_eq_zero fun b _ => ?_
                  calc D.embed k a * (D.embed k a)ᴴ * σ.mat (1, g.2) * (D.embed k₂ b * (D.embed k₂ b)ᴴ)
                      = D.embed k a * ((D.embed k a)ᴴ * σ.mat (1, g.2) * D.embed k₂ b) * (D.embed k₂ b)ᴴ := by
                          simp only [Matrix.mul_assoc]
                    _ = 0 := by rw [hzero k₂ hne a b, Matrix.mul_zero, Matrix.zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
      have hright : σ.mat (1, g.2) * D.proj k = D.proj k * σ.mat (1, g.2) * D.proj k := by
        calc σ.mat (1, g.2) * D.proj k
            = 1 * (σ.mat (1, g.2) * D.proj k) := (Matrix.one_mul _).symm
          _ = (∑ k₁ : Fin D.len, D.proj k₁) * (σ.mat (1, g.2) * D.proj k) := by rw [D.sum_proj]
          _ = ∑ k₁ : Fin D.len, D.proj k₁ * σ.mat (1, g.2) * D.proj k := by
                simp only [Finset.sum_mul, Matrix.mul_assoc]
          _ = D.proj k * σ.mat (1, g.2) * D.proj k := by
                rw [Finset.sum_eq_single k]
                · intro k₁ _ hne
                  unfold IsoDecomp.proj
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_eq_zero fun a _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_eq_zero fun b _ => ?_
                  calc D.embed k₁ a * (D.embed k₁ a)ᴴ * σ.mat (1, g.2) * (D.embed k b * (D.embed k b)ᴴ)
                      = D.embed k₁ a * ((D.embed k₁ a)ᴴ * σ.mat (1, g.2) * D.embed k b) * (D.embed k b)ᴴ := by
                          simp only [Matrix.mul_assoc]
                    _ = 0 := by rw [hzero' k₁ hne a b, Matrix.mul_zero, Matrix.zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
      exact hleft.trans hright.symm
    have h1 : D.proj k * σ.mat (g.1, 1) = σ.mat (g.1, 1) * D.proj k := by
      unfold IsoDecomp.proj
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hstar : (D.embed k a)ᴴ * σ.mat (g.1, 1) = (D.irrep k).mat g.1 * (D.embed k a)ᴴ := by
        have ht := congrArg Matrix.conjTranspose (D.intertwine k a g.1⁻¹)
        have hinv : (σ.mat (g.1⁻¹, 1))ᴴ = σ.mat (g.1, 1) := by
          rw [← σ.mat_inv]; congr 1; ext <;> simp
        have hinv2 : ((D.irrep k).mat g.1⁻¹)ᴴ = (D.irrep k).mat g.1 := by
          rw [← (D.irrep k).mat_inv, inv_inv]
        simpa [σ₁, inc₁, hinv, hinv2, Matrix.conjTranspose_mul] using ht
      have hint_g : σ.mat (g.1, 1) * D.embed k a = D.embed k a * (D.irrep k).mat g.1 :=
        D.intertwine k a g.1
      rw [Matrix.mul_assoc, hstar, ← Matrix.mul_assoc, ← hint_g, Matrix.mul_assoc]
    have hg : g = (g.1, 1) * (1, g.2) := by ext <;> simp
    rw [hg, σ.map_mul, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]
  have hlen_pos : 0 < D.len := by
    by_contra h0
    have hl0 : D.len = 0 := by omega
    have hcomp := D.sum_proj
    have hemp : (Finset.univ : Finset (Fin D.len)) = ∅ := by
      ext k; exact absurd (by omega : k.1 < 0) (Nat.not_lt_zero _)
    rw [hemp, Finset.sum_empty] at hcomp
    have h10 := congrArg (fun M : Matrix (Fin σ.dim) (Fin σ.dim) ℂ => M ⟨0, σ.dim_pos⟩ ⟨0, σ.dim_pos⟩) hcomp
    simp at h10
  let k0 : Fin D.len := ⟨0, hlen_pos⟩
  have hproj_one : D.proj k0 = 1 := by
    obtain ⟨c, hc⟩ := schur_end hirr (D.proj k0) (hproj_comm k0)
    have htr : (D.proj k0).trace ≠ 0 := by
      rw [D.proj_trace k0]
      exact mul_ne_zero (by exact_mod_cast (D.mult_pos k0).ne') (by exact_mod_cast (D.irrep k0).dim_pos.ne')
    have hc_ne : c ≠ 0 := by
      intro h0; rw [hc, h0, zero_smul, Matrix.trace_zero] at htr; exact htr rfl
    have hidem := D.proj_mul_self k0
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at hidem
    have hcsq : c * c = c := by
      have h1 := congrArg (fun M : Matrix (Fin σ.dim) (Fin σ.dim) ℂ => M ⟨0, σ.dim_pos⟩ ⟨0, σ.dim_pos⟩) hidem
      simpa using h1
    have hc1 : c = 1 := mul_right_cancel₀ hc_ne (by rw [hcsq, one_mul])
    rw [hc, hc1, one_smul]
  let η₁ := D.irrep k0
  let m := D.mult k0
  have hm_pos : 0 < m := D.mult_pos k0
  have hblock2 : ∀ (g₂ : G₂) (a b : Fin m),
      ∃ c : ℂ, (D.embed k0 a)ᴴ * σ.mat (1, g₂) * D.embed k0 b = c • 1 := by
    intro g₂ a b
    refine schur_end (D.irred k0) _ ?_
    intro g₁
    have hcomm1 : σ.mat (1, g₂) * σ₁.mat g₁ = σ₁.mat g₁ * σ.mat (1, g₂) := by
      change σ.mat (1, g₂) * σ.mat (g₁, 1) = σ.mat (g₁, 1) * σ.mat (1, g₂)
      rw [← σ.map_mul, ← σ.map_mul]; simp
    have hstar : (D.embed k0 a)ᴴ * σ₁.mat g₁ = η₁.mat g₁ * (D.embed k0 a)ᴴ := by
      have h1 := congrArg Matrix.conjTranspose (D.intertwine k0 a g₁⁻¹)
      have hinv2 : ((D.irrep k0).mat g₁⁻¹)ᴴ = η₁.mat g₁ := by
        change ((D.irrep k0).mat g₁⁻¹)ᴴ = (D.irrep k0).mat g₁
        rw [← (D.irrep k0).mat_inv, inv_inv]
      simpa [σ₁.mat_inv, hinv2, Matrix.conjTranspose_mul] using h1
    rw [Matrix.mul_assoc, ← D.intertwine k0 b g₁]
    calc (D.embed k0 a)ᴴ * σ.mat (1, g₂) * (σ₁.mat g₁ * D.embed k0 b)
        = (D.embed k0 a)ᴴ * (σ.mat (1, g₂) * σ₁.mat g₁) * D.embed k0 b := by simp only [Matrix.mul_assoc]
      _ = (D.embed k0 a)ᴴ * (σ₁.mat g₁ * σ.mat (1, g₂)) * D.embed k0 b := by rw [hcomm1]
      _ = ((D.embed k0 a)ᴴ * σ₁.mat g₁) * σ.mat (1, g₂) * D.embed k0 b := by simp only [Matrix.mul_assoc]
      _ = η₁.mat g₁ * ((D.embed k0 a)ᴴ * σ.mat (1, g₂) * D.embed k0 b) := by
            rw [hstar]; simp only [Matrix.mul_assoc]
  let M₂ : G₂ → Matrix (Fin m) (Fin m) ℂ :=
    fun g₂ => Matrix.of fun a b => Classical.choose (hblock2 g₂ a b)
  have hM₂_spec : ∀ (g₂ : G₂) (a b : Fin m),
      (D.embed k0 a)ᴴ * σ.mat (1, g₂) * D.embed k0 b = M₂ g₂ a b • 1 :=
    fun g₂ a b => Classical.choose_spec (hblock2 g₂ a b)
  let η₂ : URep G₂ :=
    { dim := m
      dim_pos := hm_pos
      mat := M₂
      map_one := by
        ext a b
        have h1 := hM₂_spec 1 a b
        have h1' : (D.embed k0 a)ᴴ * σ.mat (1, 1) * D.embed k0 b = if a = b then 1 else 0 := by
          change (D.embed k0 a)ᴴ * σ.mat 1 * D.embed k0 b = _
          rw [σ.map_one, Matrix.mul_one, D.orth_same k0 a b]
        rw [h1'] at h1
        have h0 := congrArg (fun M : Matrix (Fin η₁.dim) (Fin η₁.dim) ℂ =>
          M ⟨0, η₁.dim_pos⟩ ⟨0, η₁.dim_pos⟩) h1
        by_cases hab : a = b <;> simpa [hab, Matrix.one_apply] using h0.symm
      map_mul := fun g₂ h₂ => by
        ext a b
        have h1 := hM₂_spec (g₂ * h₂) a b
        have hlhs : (D.embed k0 a)ᴴ * σ.mat (1, g₂ * h₂) * D.embed k0 b =
            (∑ c : Fin m, M₂ g₂ a c * M₂ h₂ c b) • (1 : Matrix (Fin η₁.dim) (Fin η₁.dim) ℂ) := by
          have hpair : ((1 : G₁), g₂ * h₂) = (1, g₂) * (1, h₂) := by ext <;> simp
          rw [hpair, σ.map_mul]
          calc (D.embed k0 a)ᴴ * (σ.mat (1, g₂) * σ.mat (1, h₂)) * D.embed k0 b
              = (D.embed k0 a)ᴴ * (σ.mat (1, g₂) * (1 : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * σ.mat (1, h₂)) * D.embed k0 b := by
                  rw [Matrix.mul_one]
            _ = (D.embed k0 a)ᴴ * (σ.mat (1, g₂) * D.proj k0 * σ.mat (1, h₂)) * D.embed k0 b := by
                  rw [hproj_one]
            _ = ∑ c : Fin m, ((D.embed k0 a)ᴴ * σ.mat (1, g₂) * D.embed k0 c) *
                  ((D.embed k0 c)ᴴ * σ.mat (1, h₂) * D.embed k0 b) := by
                  unfold IsoDecomp.proj
                  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]; rfl
            _ = ∑ c : Fin m, (M₂ g₂ a c * M₂ h₂ c b) • (1 : Matrix (Fin η₁.dim) (Fin η₁.dim) ℂ) := by
                  refine Finset.sum_congr rfl fun c _ => ?_
                  rw [hM₂_spec g₂ a c, hM₂_spec h₂ c b, Matrix.smul_mul, Matrix.mul_smul,
                    Matrix.one_mul, smul_smul]
            _ = _ := by rw [Finset.sum_smul]
        rw [hlhs] at h1
        have h0 := congrArg (fun M : Matrix (Fin η₁.dim) (Fin η₁.dim) ℂ =>
          M ⟨0, η₁.dim_pos⟩ ⟨0, η₁.dim_pos⟩) h1
        simpa [Matrix.mul_apply] using h0.symm
      unitary := fun g₂ => by
        ext a b
        have hstar : (M₂ g₂)ᴴ = M₂ g₂⁻¹ := by
          ext x y
          have h1 := congrArg Matrix.conjTranspose (hM₂_spec g₂ y x)
          have hinv : (σ.mat (1, g₂))ᴴ = σ.mat (1, g₂⁻¹) := by
            rw [← σ.mat_inv]; congr 1; ext <;> simp
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hinv,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_assoc] at h1
          rw [← Matrix.mul_assoc, hM₂_spec g₂⁻¹ x y] at h1
          have h0 := congrArg (fun M : Matrix (Fin η₁.dim) (Fin η₁.dim) ℂ =>
            M ⟨0, η₁.dim_pos⟩ ⟨0, η₁.dim_pos⟩) h1
          simpa [Matrix.conjTranspose_apply] using h0.symm
        have hmul : M₂ g₂⁻¹ * M₂ g₂ = 1 := by
          have h1 : ∀ a b, (M₂ g₂⁻¹ * M₂ g₂) a b = M₂ (g₂⁻¹ * g₂) a b := by
            intro a b
            have h1 := hM₂_spec (g₂⁻¹ * g₂) a b
            have hlhs : (D.embed k0 a)ᴴ * σ.mat (1, g₂⁻¹ * g₂) * D.embed k0 b =
                (∑ c : Fin m, M₂ g₂⁻¹ a c * M₂ g₂ c b) • (1 : Matrix (Fin η₁.dim) (Fin η₁.dim) ℂ) := by
              have hpair : ((1 : G₁), g₂⁻¹ * g₂) = (1, g₂⁻¹) * (1, g₂) := by ext <;> simp
              rw [hpair, σ.map_mul]
              calc (D.embed k0 a)ᴴ * (σ.mat (1, g₂⁻¹) * σ.mat (1, g₂)) * D.embed k0 b
                  = (D.embed k0 a)ᴴ * (σ.mat (1, g₂⁻¹) * D.proj k0 * σ.mat (1, g₂)) * D.embed k0 b := by
                      rw [hproj_one, Matrix.mul_one]
                _ = ∑ c : Fin m, ((D.embed k0 a)ᴴ * σ.mat (1, g₂⁻¹) * D.embed k0 c) *
                      ((D.embed k0 c)ᴴ * σ.mat (1, g₂) * D.embed k0 b) := by
                      unfold IsoDecomp.proj
                      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]; rfl
                _ = ∑ c : Fin m, (M₂ g₂⁻¹ a c * M₂ g₂ c b) • (1 : Matrix (Fin η₁.dim) (Fin η₁.dim) ℂ) := by
                      refine Finset.sum_congr rfl fun c _ => ?_
                      rw [hM₂_spec g₂⁻¹ a c, hM₂_spec g₂ c b, Matrix.smul_mul, Matrix.mul_smul,
                        Matrix.one_mul, smul_smul]
                _ = _ := by rw [Finset.sum_smul]
            rw [hlhs] at h1
            have h0 := congrArg (fun M : Matrix (Fin η₁.dim) (Fin η₁.dim) ℂ =>
              M ⟨0, η₁.dim_pos⟩ ⟨0, η₁.dim_pos⟩) h1
            simpa [Matrix.mul_apply] using h0
          ext x y
          rw [h1 x y, inv_mul_cancel]
          have h1' := hM₂_spec 1 x y
          have h2' : (D.embed k0 x)ᴴ * σ.mat (1, 1) * D.embed k0 y = if x = y then 1 else 0 := by
            change (D.embed k0 x)ᴴ * σ.mat 1 * D.embed k0 y = _
            rw [σ.map_one, Matrix.mul_one, D.orth_same k0 x y]
          rw [h2'] at h1'
          have h0 := congrArg (fun M : Matrix (Fin η₁.dim) (Fin η₁.dim) ℂ =>
            M ⟨0, η₁.dim_pos⟩ ⟨0, η₁.dim_pos⟩) h1'
          by_cases hxy : x = y <;> simpa [hxy, Matrix.one_apply] using h0.symm
        rw [hstar, hmul] }
  let e : Fin (η₁.dim * m) ≃ Fin η₁.dim × Fin m := finProdFinEquiv.symm
  let U : Matrix (Fin (prodRep η₁ η₂).dim) (Fin σ.dim) ℂ :=
    Matrix.of fun i r => ((D.embed k0 (e i).2)ᴴ) (e i).1 r
  have hU2 : U * Uᴴ = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      star_star]
    have h1 : ∑ r : Fin σ.dim, star (D.embed k0 (e i).2 r (e i).1) * D.embed k0 (e j).2 r (e j).1 =
        ((D.embed k0 (e i).2)ᴴ * D.embed k0 (e j).2) (e i).1 (e j).1 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]; rfl
    rw [h1, D.orth_same k0 (e i).2 (e j).2]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e i ≠ e j := fun h => hij (e.injective h)
      by_cases h2 : (e i).2 = (e j).2
      · have h1' : (e i).1 ≠ (e j).1 := fun h => hne (Prod.ext h h2)
        simp [hij, h2, h1']
      · simp [hij, h2]
  have hU1 : Uᴴ * U = 1 := by
    ext r s
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_star]
    rw [Fintype.sum_equiv e _ (fun p : Fin η₁.dim × Fin m =>
      D.embed k0 p.2 r p.1 * star (D.embed k0 p.2 s p.1)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    have hsum : ∑ b : Fin m, ∑ a : Fin η₁.dim,
        D.embed k0 b r a * star (D.embed k0 b s a) = (D.proj k0) r s := by
      unfold IsoDecomp.proj
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rfl
    rw [hsum, hproj_one]
  have hU_int : ∀ g : G₁ × G₂, U * σ.mat g = (prodRep η₁ η₂).mat g * U := by
    intro g
    ext i s
    have hg : g = (g.1, 1) * (1, g.2) := by ext <;> simp
    conv_lhs => rw [hg, σ.map_mul, ← Matrix.mul_assoc]
    have hstep1 : ∀ t : Fin σ.dim, (U * σ.mat (g.1, 1)) i t =
        ((η₁.mat g.1 * (D.embed k0 (e i).2)ᴴ)) (e i).1 t := by
      intro t
      have hstar : (D.embed k0 (e i).2)ᴴ * σ.mat (g.1, 1) = η₁.mat g.1 * (D.embed k0 (e i).2)ᴴ := by
        have ht := congrArg Matrix.conjTranspose (D.intertwine k0 (e i).2 g.1⁻¹)
        have hinv : (σ.mat (g.1⁻¹, 1))ᴴ = σ.mat (g.1, 1) := by
          rw [← σ.mat_inv]; congr 1; ext <;> simp
        have hinv2 : ((D.irrep k0).mat g.1⁻¹)ᴴ = η₁.mat g.1 := by
          change ((D.irrep k0).mat g.1⁻¹)ᴴ = (D.irrep k0).mat g.1
          rw [← (D.irrep k0).mat_inv, inv_inv]
        simpa [σ₁, inc₁, hinv, hinv2, Matrix.conjTranspose_mul] using ht
      have hrow : (U * σ.mat (g.1, 1)) i t = ((D.embed k0 (e i).2)ᴴ * σ.mat (g.1, 1)) (e i).1 t := by
        simp [U, Matrix.mul_apply]; rfl
      rw [hrow, hstar]
    have hlhs : (U * σ.mat (g.1, 1) * σ.mat (1, g.2)) i s =
        ((η₁.mat g.1 * ((D.embed k0 (e i).2)ᴴ * σ.mat (1, g.2)))) (e i).1 s := by
      rw [Matrix.mul_apply]
      have hrow : ∑ r, (U * σ.mat (g.1, 1)) i r * σ.mat (1, g.2) r s =
          ∑ r, (η₁.mat g.1 * (D.embed k0 (e i).2)ᴴ) (e i).1 r * σ.mat (1, g.2) r s :=
        Finset.sum_congr rfl fun r _ => by rw [hstep1 r]
      rw [hrow]
      change ((η₁.mat g.1 * (D.embed k0 (e i).2)ᴴ) * σ.mat (1, g.2)) (e i).1 s = _
      rw [Matrix.mul_assoc]
    rw [hlhs]
    have hproj2 : (D.embed k0 (e i).2)ᴴ * σ.mat (1, g.2) =
        ∑ b : Fin m, M₂ g.2 (e i).2 b • (D.embed k0 b)ᴴ := by
      calc (D.embed k0 (e i).2)ᴴ * σ.mat (1, g.2)
          = (D.embed k0 (e i).2)ᴴ * σ.mat (1, g.2) * 1 := (Matrix.mul_one _).symm
        _ = (D.embed k0 (e i).2)ᴴ * σ.mat (1, g.2) * D.proj k0 := by rw [hproj_one]
        _ = ∑ b : Fin m, ((D.embed k0 (e i).2)ᴴ * σ.mat (1, g.2) * D.embed k0 b) * (D.embed k0 b)ᴴ := by
              unfold IsoDecomp.proj; simp only [Matrix.mul_sum, Matrix.mul_assoc]; rfl
        _ = ∑ b : Fin m, M₂ g.2 (e i).2 b • (D.embed k0 b)ᴴ := by
              refine Finset.sum_congr rfl fun b _ => by
                rw [hM₂_spec g.2 (e i).2 b, Matrix.smul_mul, Matrix.one_mul]
    rw [hproj2, Matrix.mul_sum]
    simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      prodRep, Matrix.mul_apply, Matrix.of_apply, U]
    symm
    rw [Fintype.sum_equiv e _ (fun p : Fin η₁.dim × Fin m =>
      (η₁.mat g.1 (e i).1 p.1 * M₂ g.2 (e i).2 p.2) * ((D.embed k0 p.2)ᴴ) p.1 s) (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have heqv : EquivRep σ (prodRep η₁ η₂) := ⟨U, hU1, hU2, hU_int⟩
  have hprod_irred : IsIrred (prodRep η₁ η₂) := heqv.isIrred hirr
  have hη₂_irred : IsIrred η₂ := by
    intro W hW
    let Wbig : Submodule ℂ (EuclideanSpace ℂ (Fin (prodRep η₁ η₂).dim)) :=
      { carrier := {v | ∀ a : Fin η₁.dim, WithLp.toLp 2 (fun b : Fin m => v.ofLp (e.symm (a, b))) ∈ W},
        zero_mem' := fun a => by convert W.zero_mem using 1; ext b; rfl,
        smul_mem' := fun c v hv a => by
          have := W.smul_mem c (hv a)
          convert this using 1; ext b; rfl, add_mem' := fun h1 h2 a => by
          have := W.add_mem (h1 a) (h2 a)
          convert this using 1; ext b; rfl }
    have hWbig_inv : ∀ g : G₁ × G₂, ∀ v ∈ Wbig, (prodRep η₁ η₂).actLin g v ∈ Wbig := by
      intro g v hv a
      have hvec : WithLp.toLp 2 (fun b : Fin m => ((prodRep η₁ η₂).actLin g v).ofLp (e.symm (a, b))) =
          ∑ a' : Fin η₁.dim, η₁.mat g.1 a a' • η₂.actLin g.2 (WithLp.toLp 2 (fun b : Fin m => v.ofLp (e.symm (a', b)))) := by
        ext b
        change ((prodRep η₁ η₂).mat g *ᵥ v.ofLp) (e.symm (a, b)) =
          (∑ a' : Fin η₁.dim, η₁.mat g.1 a a' •
            η₂.actLin g.2 (WithLp.toLp 2 (fun b : Fin m => v.ofLp (e.symm (a', b))))).ofLp b
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        have hrhs : ∀ a' : Fin η₁.dim,
            (η₂.actLin g.2 (WithLp.toLp 2 (fun b : Fin m => v.ofLp (e.symm (a', b))))).ofLp b =
              ∑ b' : Fin m, η₂.mat g.2 b b' * v.ofLp (e.symm (a', b')) := fun a' => by
          change (η₂.mat g.2 *ᵥ (fun b' : Fin m => v.ofLp (e.symm (a', b')))) b = _
          simp only [Matrix.mulVec, dotProduct]; rfl
        simp_rw [hrhs]
        change ∑ k : Fin (η₁.dim * m),
            (η₁.mat g.1 (e (e.symm (a, b))).1 (e k).1 * η₂.mat g.2 (e (e.symm (a, b))).2 (e k).2) *
              v.ofLp k = _
        rw [e.apply_symm_apply]
        rw [Fintype.sum_equiv e _ (fun p : Fin η₁.dim × Fin m =>
          (η₁.mat g.1 a p.1 * η₂.mat g.2 b p.2) * v.ofLp (e.symm p))
          (fun k => by simp [e.symm_apply_apply])]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => by ring
      rw [hvec]
      exact Submodule.sum_mem _ fun a' _ => Submodule.smul_mem _ _ (hW g.2 _ (hv a'))
    rcases hprod_irred Wbig hWbig_inv with hbot | htop
    · left
      rw [Submodule.eq_bot_iff]
      intro w hw
      let v : EuclideanSpace ℂ (Fin (prodRep η₁ η₂).dim) :=
        WithLp.toLp 2 (fun i => if (e i).1 = ⟨0, η₁.dim_pos⟩ then w.ofLp (e i).2 else 0)
      have hv_mem : v ∈ Wbig := by
        intro a
        by_cases ha : a = ⟨0, η₁.dim_pos⟩
        · convert hw using 1; ext b; simp [v, e.apply_symm_apply, ha]
        · convert W.zero_mem using 1; ext b; simp [v, e.apply_symm_apply, ha]
      rw [hbot, Submodule.mem_bot] at hv_mem
      ext b
      have h0 := congr_arg (fun x : EuclideanSpace ℂ (Fin (prodRep η₁ η₂).dim) =>
        x.ofLp (e.symm (⟨0, η₁.dim_pos⟩, b))) hv_mem
      simpa [v, e.apply_symm_apply, WithLp.ofLp_zero] using h0
    · right
      rw [Submodule.eq_top_iff']
      intro w
      let v : EuclideanSpace ℂ (Fin (prodRep η₁ η₂).dim) :=
        WithLp.toLp 2 (fun i => w.ofLp (e i).2)
      have hv_mem : v ∈ Wbig := by rw [htop]; trivial
      have h0 := hv_mem ⟨0, η₁.dim_pos⟩
      convert h0 using 1; ext b; simp [v, e.apply_symm_apply]
  exact ⟨η₁, η₂, D.irred k0, hη₂_irred, heqv⟩

/-- Evaluate a real group-algebra element `a : G → ℝ` in a unitary representation `ρ`. -/
def evalAlg [Fintype G] (ρ : URep G) (a : G → ℝ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
  ∑ g : G, (a g : ℂ) • ρ.mat g

lemma evalAlg_isHermitian [Fintype G] (ρ : URep G) {a : G → ℝ} (hsym : ∀ g : G, a g⁻¹ = a g) :
    (evalAlg ρ a).IsHermitian := by
  unfold evalAlg
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  let e : G ≃ G := Equiv.inv G
  rw [← Fintype.sum_equiv e (fun g => ((a (e g) : ℂ) • ρ.mat (e g))ᴴ)
    (fun g => ((a g : ℂ) • ρ.mat g)ᴴ) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [e, Equiv.inv_apply, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    ← ρ.mat_inv, inv_inv, hsym g]

lemma evalAlg_equiv_conj [Fintype G] {ρ₁ ρ₂ : URep G}
    (U : Matrix (Fin ρ₂.dim) (Fin ρ₁.dim) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hint : ∀ g : G, U * ρ₁.mat g = ρ₂.mat g * U) (a : G → ℝ) :
    U * evalAlg ρ₁ a * Uᴴ = evalAlg ρ₂ a := by
  unfold evalAlg
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hint g, Matrix.mul_assoc, hU2, Matrix.mul_one]

/-- Eigenvalue count of `evalAlg σ a` splits as the sum over the isotypic decomposition `D`. -/
theorem eigCount_evalAlg_isoDecomp [Fintype G] (σ : URep G) (D : IsoDecomp σ)
    {a : G → ℝ} (hsym : ∀ g : G, a g⁻¹ = a g) (thresh : ℝ) :
    eigCount (evalAlg_isHermitian σ hsym) thresh =
      ∑ k : Fin D.len, D.mult k * eigCount (evalAlg_isHermitian (D.irrep k) hsym) thresh := by
  let Idx := Σ k : Fin D.len, Fin (D.mult k) × Fin (D.irrep k).dim
  let bVec : Idx → EuclideanSpace ℂ (Fin σ.dim) := fun ⟨k, c, j⟩ =>
    WithLp.toLp 2 (D.embed k c *ᵥ ((evalAlg_isHermitian (D.irrep k) hsym).eigenvectorBasis j).ofLp)
  have horth : Orthonormal ℂ bVec := by
    rw [orthonormal_iff_ite]
    intro ⟨k₁, c₁, j₁⟩ ⟨k₂, c₂, j₂⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (D.embed k₁ c₁ *ᵥ ((evalAlg_isHermitian (D.irrep k₁) hsym).eigenvectorBasis j₁).ofLp) ⬝ᵥ
      (D.embed k₂ c₂ *ᵥ ((evalAlg_isHermitian (D.irrep k₂) hsym).eigenvectorBasis j₂).ofLp) = _
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [D.orth_same k₁ c₁ c₂]
      by_cases hc : c₁ = c₂
      · subst hc
        simp only [ite_true, Matrix.one_mulVec]
        have hin := (evalAlg_isHermitian (D.irrep k₁) hsym).eigenvectorBasis.orthonormal
        rw [orthonormal_iff_ite] at hin
        have hj := hin j₁ j₂
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hj
        by_cases hjj : j₁ = j₂
        · subst hjj; simpa using hj
        · have hne : (⟨k₁, c₁, j₁⟩ : Idx) ≠ ⟨k₁, c₁, j₂⟩ := fun h => hjj (by cases h; rfl)
          simpa [hjj, hne] using hj
      · have hne : (⟨k₁, c₁, j₁⟩ : Idx) ≠ ⟨k₁, c₂, j₂⟩ := fun h => hc (by cases h; rfl)
        simp [hc, hne]
    · have hne : (⟨k₁, c₁, j₁⟩ : Idx) ≠ ⟨k₂, c₂, j₂⟩ := fun h => hk (by cases h; rfl)
      rw [D.orth_ne k₁ k₂ hk c₁ c₂, Matrix.zero_mulVec, dotProduct_zero]
      simp [hne]
  have hcard : Fintype.card Idx = σ.dim := by
    have htr := congrArg Matrix.trace D.complete
    simp only [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htr
    have hterm : ∀ k : Fin D.len,
        ∑ c : Fin (D.mult k), (D.embed k c * (D.embed k c)ᴴ).trace =
        ((D.mult k * (D.irrep k).dim : ℕ) : ℂ) := fun k => by
      have h1 : ∀ c : Fin (D.mult k), (D.embed k c * (D.embed k c)ᴴ).trace = ((D.irrep k).dim : ℂ) := fun c => by
        rw [Matrix.trace_mul_comm, D.orth_same k c c]; simp
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    simp_rw [hterm] at htr
    have htr' : ((∑ k : Fin D.len, D.mult k * (D.irrep k).dim : ℕ) : ℂ) = (σ.dim : ℂ) := by
      simpa [Nat.cast_sum, Nat.cast_mul] using htr
    have hnat : ∑ k : Fin D.len, D.mult k * (D.irrep k).dim = σ.dim :=
      Nat.cast_injective htr'
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_prod, Fintype.card_fin]
    exact hnat
  let b : OrthonormalBasis Idx ℂ (EuclideanSpace ℂ (Fin σ.dim)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      rw [Submodule.orthogonal_eq_bot_iff]
      have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range bVec)) =
          Module.finrank ℂ (EuclideanSpace ℂ (Fin σ.dim)) := by
        rw [finrank_span_eq_card horth.linearIndependent, hcard]; simp
      exact Submodule.eq_top_of_finrank_eq hdim)
  let lam : Idx → ℝ := fun ⟨k, _, j⟩ => (evalAlg_isHermitian (D.irrep k) hsym).eigenvalues j
  have heig : ∀ p : Idx, evalAlg σ a *ᵥ (b p).ofLp = (lam p : ℂ) • (b p).ofLp := by
    intro ⟨k, c, j⟩
    have hb : b ⟨k, c, j⟩ = bVec ⟨k, c, j⟩ := by
      simp [b, OrthonormalBasis.mkOfOrthogonalEqBot]
    rw [hb]
    dsimp only [bVec, lam, WithLp.ofLp_toLp]
    rw [Matrix.mulVec_mulVec]
    have hint : evalAlg σ a * D.embed k c = D.embed k c * evalAlg (D.irrep k) a := by
      unfold evalAlg
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      refine Finset.sum_congr rfl fun g _ => by rw [D.intertwine k c g]
    have hmul_j : evalAlg (D.irrep k) a *ᵥ ((evalAlg_isHermitian (D.irrep k) hsym).eigenvectorBasis j).ofLp =
        (lam ⟨k, c, j⟩ : ℂ) • ((evalAlg_isHermitian (D.irrep k) hsym).eigenvectorBasis j).ofLp := by
      ext r
      have hr := congr_fun ((evalAlg_isHermitian (D.irrep k) hsym).mulVec_eigenvectorBasis j) r
      simpa [lam, Pi.smul_apply, Complex.real_smul] using hr
    rw [hint, ← Matrix.mulVec_mulVec, hmul_j, Matrix.mulVec_smul]
  rw [eigCount_eq_card_eigenbasis (evalAlg_isHermitian σ hsym) b lam heig thresh]
  have hpart : (Finset.univ.filter fun p : Idx => lam p ≤ thresh).card =
      ∑ k : Fin D.len, D.mult k * eigCount (evalAlg_isHermitian (D.irrep k) hsym) thresh := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    have hconst : ∀ _c : Fin (D.mult k),
        (∑ j : Fin (D.irrep k).dim, if (evalAlg_isHermitian (D.irrep k) hsym).eigenvalues j ≤ thresh then 1 else 0) =
        eigCount (evalAlg_isHermitian (D.irrep k) hsym) thresh := fun _ => by
      unfold eigCount; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    dsimp only [lam]
    rw [Finset.sum_congr rfl (fun c _ => hconst c), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  exact hpart

private lemma eigCount_congr {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (thresh : ℝ) :
    eigCount hA thresh = eigCount hB thresh := by
  subst h; rfl

private lemma isHermitian_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ i ∈ s, (A i).IsHermitian) :
    (∑ i ∈ s, A i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl hA

/-- Tensor product of a finite family of unitary matrix representations `∀ j : Fin M, URep (G j)`. -/
def piProdRep {M : ℕ} {G : Fin M → Type*} [∀ j, Group (G j)]
    (ρ : ∀ j : Fin M, URep (G j)) : URep (∀ j : Fin M, G j) :=
  let d := ∏ j : Fin M, (ρ j).dim
  let e : Fin d ≃ (∀ j : Fin M, Fin (ρ j).dim) :=
    (Fintype.equivFinOfCardEq (by simp [d, Fintype.card_pi])).symm
  { dim := d
    dim_pos := Finset.prod_pos fun j _ => (ρ j).dim_pos
    mat := fun g => Matrix.of fun i k => ∏ j : Fin M, (ρ j).mat (g j) (e i j) (e k j)
    map_one := by
      ext i k
      simp only [Matrix.of_apply, Pi.one_apply, Matrix.one_apply]
      have h1 : ∀ j : Fin M, (ρ j).mat 1 (e i j) (e k j) = if e i j = e k j then (1 : ℂ) else 0 := fun j => by
        rw [(ρ j).map_one, Matrix.one_apply]
      simp_rw [h1, Finset.prod_boole]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : ¬ ∀ j : Fin M, e i j = e k j := fun hall => hik (e.injective (funext hall))
        simp [hik, hne]
    map_mul := fun g h => by
      ext i k
      simp only [Matrix.of_apply, Matrix.mul_apply, Pi.mul_apply]
      rw [Fintype.sum_equiv e _ (fun f : ∀ j : Fin M, Fin (ρ j).dim =>
        (∏ j : Fin M, (ρ j).mat (g j) (e i j) (f j)) *
        (∏ j : Fin M, (ρ j).mat (h j) (f j) (e k j))) (fun _ => rfl)]
      have hmul : ∀ f : ∀ j : Fin M, Fin (ρ j).dim,
          (∏ j : Fin M, (ρ j).mat (g j) (e i j) (f j)) *
          (∏ j : Fin M, (ρ j).mat (h j) (f j) (e k j)) =
          ∏ j : Fin M, ((ρ j).mat (g j) (e i j) (f j) * (ρ j).mat (h j) (f j) (e k j)) := fun f =>
        (Finset.prod_mul_distrib).symm
      simp_rw [hmul]
      rw [← Fintype.prod_sum (fun (j : Fin M) (a : Fin (ρ j).dim) =>
        (ρ j).mat (g j) (e i j) a * (ρ j).mat (h j) a (e k j))]
      refine Finset.prod_congr rfl fun j _ => by rw [(ρ j).map_mul]; rfl
    unitary := fun g => by
      ext i k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Fintype.sum_equiv e _ (fun f : ∀ j : Fin M, Fin (ρ j).dim =>
        star (∏ j : Fin M, (ρ j).mat (g j) (f j) (e i j)) *
        (∏ j : Fin M, (ρ j).mat (g j) (f j) (e k j))) (fun _ => rfl)]
      have hmul : ∀ f : ∀ j : Fin M, Fin (ρ j).dim,
          star (∏ j : Fin M, (ρ j).mat (g j) (f j) (e i j)) *
          (∏ j : Fin M, (ρ j).mat (g j) (f j) (e k j)) =
          ∏ j : Fin M, (star ((ρ j).mat (g j) (f j) (e i j)) * (ρ j).mat (g j) (f j) (e k j)) := fun f => by
        rw [star_prod, ← Finset.prod_mul_distrib]
      simp_rw [hmul]
      rw [← Fintype.prod_sum (fun (j : Fin M) (a : Fin (ρ j).dim) =>
        star ((ρ j).mat (g j) a (e i j)) * (ρ j).mat (g j) a (e k j))]
      have h1 : ∀ j : Fin M,
          ∑ a : Fin (ρ j).dim, star ((ρ j).mat (g j) a (e i j)) * (ρ j).mat (g j) a (e k j) =
          if e i j = e k j then (1 : ℂ) else 0 := fun j => by
        have hu := congrArg (fun M => M (e i j) (e k j)) ((ρ j).unitary (g j))
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      simp_rw [h1, Finset.prod_boole]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : ¬ ∀ j : Fin M, e i j = e k j := fun hall => hik (e.injective (funext hall))
        simp [hik, hne] }

/-- Eigenvalue count of `∑ j, evalAlg_j` on `piProdRep ρ`. -/
lemma eigCount_piProdRep {M : ℕ} {G : Fin M → Type*} [∀ j, Group (G j)]
    [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]
    (ρ : ∀ j : Fin M, URep (G j))
    (a : ∀ j : Fin M, G j → ℝ) (hsym : ∀ j g, a j g⁻¹ = a j g) (thresh : ℝ) :
    let H : Matrix (Fin (piProdRep ρ).dim) (Fin (piProdRep ρ).dim) ℂ :=
      ∑ j : Fin M, ∑ g : G j, (a j g : ℂ) • (piProdRep ρ).mat (Pi.mulSingle j g)
    have hH : H.IsHermitian :=
      isHermitian_sum Finset.univ _ fun j _ =>
        evalAlg_isHermitian ((piProdRep ρ).comap (MonoidHom.mulSingle G j)) (hsym j)
    eigCount hH thresh =
      ((Finset.univ : Finset (∀ j : Fin M, Fin (ρ j).dim)).filter fun f =>
        ∑ j : Fin M, (evalAlg_isHermitian (ρ j) (hsym j)).eigenvalues (f j) ≤ thresh).card := by
  intro H hH
  let e : Fin (piProdRep ρ).dim ≃ (∀ j : Fin M, Fin (ρ j).dim) :=
    (Fintype.equivFinOfCardEq (by simp [piProdRep, Fintype.card_pi])).symm
  let Hj : ∀ j : Fin M, (evalAlg (ρ j) (a j)).IsHermitian := fun j => evalAlg_isHermitian (ρ j) (hsym j)
  let bVec : (∀ j : Fin M, Fin (ρ j).dim) → EuclideanSpace ℂ (Fin (piProdRep ρ).dim) := fun f =>
    WithLp.toLp 2 (fun i => ∏ j : Fin M, ((Hj j).eigenvectorBasis (f j)).ofLp (e i j))
  have horth : Orthonormal ℂ bVec := by
    rw [orthonormal_iff_ite]
    intro f₁ f₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change ∑ i : Fin (piProdRep ρ).dim, star (∏ j : Fin M, ((Hj j).eigenvectorBasis (f₁ j)).ofLp (e i j)) *
      (∏ j : Fin M, ((Hj j).eigenvectorBasis (f₂ j)).ofLp (e i j)) = _
    rw [Fintype.sum_equiv e _ (fun r : ∀ j : Fin M, Fin (ρ j).dim =>
      star (∏ j : Fin M, ((Hj j).eigenvectorBasis (f₁ j)).ofLp (r j)) *
      (∏ j : Fin M, ((Hj j).eigenvectorBasis (f₂ j)).ofLp (r j))) (fun _ => rfl)]
    have hmul : ∀ r : ∀ j : Fin M, Fin (ρ j).dim,
        star (∏ j : Fin M, ((Hj j).eigenvectorBasis (f₁ j)).ofLp (r j)) *
        (∏ j : Fin M, ((Hj j).eigenvectorBasis (f₂ j)).ofLp (r j)) =
        ∏ j : Fin M, (star (((Hj j).eigenvectorBasis (f₁ j)).ofLp (r j)) *
          ((Hj j).eigenvectorBasis (f₂ j)).ofLp (r j)) := fun r => by
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hmul]
    rw [← Fintype.prod_sum (fun (j : Fin M) (r : Fin (ρ j).dim) =>
      star (((Hj j).eigenvectorBasis (f₁ j)).ofLp r) * ((Hj j).eigenvectorBasis (f₂ j)).ofLp r)]
    have h1 : ∀ j : Fin M,
        ∑ r : Fin (ρ j).dim, star (((Hj j).eigenvectorBasis (f₁ j)).ofLp r) *
          ((Hj j).eigenvectorBasis (f₂ j)).ofLp r =
        if f₁ j = f₂ j then (1 : ℂ) else 0 := fun j => by
      have ho := (orthonormal_iff_ite.mp (Hj j).eigenvectorBasis.orthonormal) (f₁ j) (f₂ j)
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at ho
    simp_rw [h1, Finset.prod_boole]
    by_cases hf : f₁ = f₂
    · subst hf; simp
    · have hne : ¬ ∀ j : Fin M, f₁ j = f₂ j := fun hall => hf (funext hall)
      simp [hf, hne]
  let b : OrthonormalBasis (∀ j : Fin M, Fin (ρ j).dim) ℂ (EuclideanSpace ℂ (Fin (piProdRep ρ).dim)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      rw [Submodule.orthogonal_eq_bot_iff]
      have hd : Module.finrank ℂ (Submodule.span ℂ (Set.range bVec)) =
          Module.finrank ℂ (EuclideanSpace ℂ (Fin (piProdRep ρ).dim)) := by
        rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_pi, finrank_euclideanSpace_fin]
        simp [piProdRep]
      exact Submodule.eq_top_of_finrank_eq hd)
  have heig : ∀ f : ∀ j : Fin M, Fin (ρ j).dim,
      H *ᵥ (b f).ofLp = ((∑ j : Fin M, (Hj j).eigenvalues (f j) : ℝ) : ℂ) • (b f).ofLp := by
    intro f
    have hb : b f = bVec f := by simp [b, OrthonormalBasis.mkOfOrthogonalEqBot]
    rw [hb]
    ext i
    change ((∑ j : Fin M, ∑ g : G j, (a j g : ℂ) • (piProdRep ρ).mat (Pi.mulSingle j g)) *ᵥ (bVec f).ofLp) i = _
    rw [Matrix.sum_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    have hsm : ∀ g : G j,
        (((a j g : ℂ) • (piProdRep ρ).mat (Pi.mulSingle j g)) *ᵥ (bVec f).ofLp) i =
        (a j g : ℂ) * ∑ k : Fin (piProdRep ρ).dim,
          (∏ j' : Fin M, (ρ j').mat ((Pi.mulSingle j g) j') (e i j') (e k j')) *
          (∏ j' : Fin M, ((Hj j').eigenvectorBasis (f j')).ofLp (e k j')) := fun g => by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      congr 1
    simp_rw [hsm]
    simp only [bVec]
    have hterm : ∀ (g : G j) (k : Fin (piProdRep ρ).dim),
        (∏ j' : Fin M, (ρ j').mat ((Pi.mulSingle j g) j') (e i j') (e k j')) *
        (∏ j' : Fin M, ((Hj j').eigenvectorBasis (f j')).ofLp (e k j')) =
        ((ρ j).mat g (e i j) (e k j) * ((Hj j).eigenvectorBasis (f j)).ofLp (e k j)) *
        ∏ j' ∈ Finset.univ.erase j,
          ((if e i j' = e k j' then (1 : ℂ) else 0) * ((Hj j').eigenvectorBasis (f j')).ofLp (e k j')) := by
      intro g k
      rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [Pi.mulSingle_eq_same]
      congr 1
      refine Finset.prod_congr rfl fun j' hj' => ?_
      rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj'), (ρ j').map_one, Matrix.one_apply]
    have hsum_k : ∀ g : G j,
        ∑ k : Fin (piProdRep ρ).dim, (∏ j' : Fin M, (ρ j').mat ((Pi.mulSingle j g) j') (e i j') (e k j')) *
          (∏ j' : Fin M, ((Hj j').eigenvectorBasis (f j')).ofLp (e k j')) =
        (∑ r : Fin (ρ j).dim, (ρ j).mat g (e i j) r * ((Hj j).eigenvectorBasis (f j)).ofLp r) *
          ∏ j' ∈ Finset.univ.erase j, ((Hj j').eigenvectorBasis (f j')).ofLp (e i j') := by
      intro g
      simp_rw [hterm g]
      rw [Fintype.sum_equiv e _ (fun r : ∀ j' : Fin M, Fin (ρ j').dim =>
        ((ρ j).mat g (e i j) (r j) * ((Hj j).eigenvectorBasis (f j)).ofLp (r j)) *
        ∏ j' ∈ Finset.univ.erase j,
          ((if e i j' = r j' then (1 : ℂ) else 0) * ((Hj j').eigenvectorBasis (f j')).ofLp (r j')))
        (fun _ => rfl)]
      have hfilt : ∑ r : ∀ j' : Fin M, Fin (ρ j').dim,
            ((ρ j).mat g (e i j) (r j) * ((Hj j).eigenvectorBasis (f j)).ofLp (r j)) *
            ∏ j' ∈ Finset.univ.erase j,
              ((if e i j' = r j' then (1 : ℂ) else 0) * ((Hj j').eigenvectorBasis (f j')).ofLp (r j')) =
          ∑ r ∈ Finset.univ.filter (fun r : ∀ j' : Fin M, Fin (ρ j').dim => ∀ j' ≠ j, r j' = e i j'),
            ((ρ j).mat g (e i j) (r j) * ((Hj j).eigenvectorBasis (f j)).ofLp (r j)) *
            ∏ j' ∈ Finset.univ.erase j,
              ((if e i j' = r j' then (1 : ℂ) else 0) * ((Hj j').eigenvectorBasis (f j')).ofLp (r j')) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
        obtain ⟨j₀, hj₀ne, hj₀⟩ := hnot
        have hmem : j₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ _⟩
        have hzero : ∏ j' ∈ Finset.univ.erase j,
            ((if e i j' = r j' then (1 : ℂ) else 0) * ((Hj j').eigenvectorBasis (f j')).ofLp (r j')) = 0 :=
          Finset.prod_eq_zero hmem (by simp [Ne.symm hj₀])
        rw [hzero, mul_zero]
      rw [hfilt, Finset.sum_mul]
      refine (Finset.sum_bij (fun r _ => Function.update (e i) j r) ?_ ?_ ?_ ?_).symm
      · intro r _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j' hj' => Function.update_of_ne hj' _ _⟩
      · intro r₁ _ r₂ _ h
        have := congr_fun h j; simpa using this
      · intro r hr
        have hall := (Finset.mem_filter.mp hr).2
        refine ⟨r j, Finset.mem_univ _, ?_⟩
        funext j'; by_cases hjj : j' = j
        · subst hjj; simp
        · simp [Function.update_of_ne hjj, hall j' hjj]
      · intro r _
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j' hj' => ?_
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
    simp_rw [hsum_k]
    have hmul_a : (∑ g : G j, (a j g : ℂ) *
          ((∑ r : Fin (ρ j).dim, (ρ j).mat g (e i j) r * ((Hj j).eigenvectorBasis (f j)).ofLp r) *
            ∏ j' ∈ Finset.univ.erase j, ((Hj j').eigenvectorBasis (f j')).ofLp (e i j'))) =
        ((evalAlg (ρ j) (a j) *ᵥ ((Hj j).eigenvectorBasis (f j)).ofLp) (e i j)) *
          ∏ j' ∈ Finset.univ.erase j, ((Hj j').eigenvectorBasis (f j')).ofLp (e i j') := by
      simp only [← mul_assoc, ← Finset.sum_mul]
      congr 1
      unfold evalAlg
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun g _ => by
        rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; rfl
    rw [hmul_a, (Hj j).mulVec_eigenvectorBasis (f j)]
    simp only [Pi.smul_apply, Complex.real_smul, mul_assoc]
    congr 1
    exact Finset.mul_prod_erase Finset.univ
      (fun j' => ((Hj j').eigenvectorBasis (f j')).ofLp (e i j')) (Finset.mem_univ j)
  exact eigCount_eq_card_eigenbasis hH b (fun f => ∑ j : Fin M, (Hj j).eigenvalues (f j)) heig thresh

private theorem piProdRep_irrep_decomp :
    ∀ (M : ℕ) (G : Fin M → Type*) [∀ j, Group (G j)] [∀ j, Fintype (G j)]
      [∀ j, DecidableEq (G j)] (η : URep (∀ j : Fin M, G j)), IsIrred η →
      ∃ τ : ∀ j : Fin M, Fin (irrCount (G j)),
        EquivRep η (piProdRep fun j => irrRep (G j) (τ j)) := by
  intro M
  induction M with
  | zero =>
    intro G _ _ _ η hirr
    have hdim1 : η.dim = 1 := by
      by_contra hne
      have hgt : 1 < η.dim := by have := η.dim_pos; omega
      let e0 : EuclideanSpace ℂ (Fin η.dim) := WithLp.toLp 2 (Pi.single ⟨0, η.dim_pos⟩ (1 : ℂ))
      let e1 : EuclideanSpace ℂ (Fin η.dim) := WithLp.toLp 2 (Pi.single ⟨1, hgt⟩ (1 : ℂ))
      let W : Submodule ℂ (EuclideanSpace ℂ (Fin η.dim)) := Submodule.span ℂ {e0}
      have hW_inv : ∀ g : (∀ j : Fin 0, G j), ∀ v ∈ W, η.actLin g v ∈ W := by
        intro g v hv; have hg1 : g = 1 := funext fun j => Fin.elim0 j; rw [hg1, η.actLin_one]; exact hv
      rcases hirr W hW_inv with hbot | htop
      · have hmem : e0 ∈ W := Submodule.subset_span (Set.mem_singleton _)
        rw [hbot, Submodule.mem_bot] at hmem
        have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin η.dim) => v.ofLp ⟨0, η.dim_pos⟩) hmem
        simp [e0] at h0
      · have hmem : e1 ∈ W := by rw [htop]; trivial
        rw [Submodule.mem_span_singleton] at hmem; obtain ⟨c, hc⟩ := hmem
        have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin η.dim) => v.ofLp ⟨1, hgt⟩) hc
        have hne01 : (⟨1, hgt⟩ : Fin η.dim) ≠ ⟨0, η.dim_pos⟩ := by simp [Fin.ext_iff]
        simp [e0, e1, hne01] at h0
    refine ⟨fun j => Fin.elim0 j, Matrix.of fun _ _ => 1, ?_, ?_, fun g => ?_⟩
    · ext i j
      have hi : i = ⟨0, η.dim_pos⟩ := Fin.ext (by have := i.2; omega)
      have hj : j = ⟨0, η.dim_pos⟩ := Fin.ext (by have := j.2; omega)
      subst hi; subst hj
      have hdim_pi : (piProdRep fun j : Fin 0 => irrRep (G j) (Fin.elim0 j)).dim = 1 := by
        simp [piProdRep]
      rw [Matrix.mul_apply, Matrix.one_apply_eq]
      simp [Matrix.conjTranspose_apply, Matrix.of_apply, hdim_pi]
    · ext i j
      have hdim_pi : (piProdRep fun j : Fin 0 => irrRep (G j) (Fin.elim0 j)).dim = 1 := by
        simp [piProdRep]
      have hi2 : i.1 < 1 := hdim_pi ▸ i.2
      have hj2 : j.1 < 1 := hdim_pi ▸ j.2
      have hij : i = j := Fin.ext (by omega)
      subst hij
      rw [Matrix.mul_apply, Matrix.one_apply_eq]
      simp [Matrix.conjTranspose_apply, Matrix.of_apply, hdim1]
    · have hg1 : g = 1 := funext fun j => Fin.elim0 j
      rw [hg1, η.map_one, (piProdRep _).map_one, Matrix.mul_one, Matrix.one_mul]
  | succ M ih =>
    intro G _ _ _ η hirr
    let G' : Fin M → Type _ := fun j => G j.succ
    let splitEquiv : (G 0 × (∀ j : Fin M, G' j)) ≃* (∀ j : Fin (M + 1), G j) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext fun j => rfl)
        right_inv := fun f => funext fun j => Fin.cases rfl (fun _ => rfl) j
        map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => funext fun j => Fin.cases rfl (fun _ => rfl) j }
    let η_prod : URep (G 0 × (∀ j : Fin M, G' j)) := η.comap splitEquiv.toMonoidHom
    have hirr_prod : IsIrred η_prod := by
      intro W hW
      exact hirr W fun g v hv => by
        have hg : g = splitEquiv (splitEquiv.symm g) := (splitEquiv.apply_symm_apply g).symm
        rw [hg]; exact hW (splitEquiv.symm g) v hv
    obtain ⟨φ₀, φ_tail, hφ₀_irr, hφt_irr, heqv_prod⟩ := irrep_prod_decomp hirr_prod
    obtain ⟨k₀, hk₀⟩ := exists_equiv_irrRep hφ₀_irr
    obtain ⟨τ_tail, hτ_eq⟩ := ih G' φ_tail hφt_irr
    let τ : ∀ j : Fin (M + 1), Fin (irrCount (G j)) := Fin.cons k₀ τ_tail
    refine ⟨τ, ?_⟩
    obtain ⟨U₀, hU01, hU02, hU0int⟩ := hk₀
    obtain ⟨Ut, hUt1, hUt2, hUtint⟩ := hτ_eq
    have hprod_step : EquivRep (prodRep φ₀ φ_tail)
        (prodRep (irrRep (G 0) k₀) (piProdRep fun j => irrRep (G' j) (τ_tail j))) := by
      let e1 := (finProdFinEquiv (m := φ₀.dim) (n := φ_tail.dim)).symm
      let e2 := (finProdFinEquiv (m := (irrRep (G 0) k₀).dim)
        (n := (piProdRep fun j => irrRep (G' j) (τ_tail j)).dim)).symm
      refine ⟨Matrix.of fun i j => U₀ (e2 i).1 (e1 j).1 * Ut (e2 i).2 (e1 j).2, ?_, ?_, ?_⟩
      · ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Fintype.sum_equiv e2 _ (fun p =>
          star (U₀ p.1 (e1 i).1 * Ut p.2 (e1 i).2) * (U₀ p.1 (e1 j).1 * Ut p.2 (e1 j).2)) (fun _ => rfl),
          Fintype.sum_prod_type]
        have hfac : ∀ a, ∑ b, star (U₀ a (e1 i).1 * Ut b (e1 i).2) * (U₀ a (e1 j).1 * Ut b (e1 j).2) =
            (star (U₀ a (e1 i).1) * U₀ a (e1 j).1) * ∑ b, star (Ut b (e1 i).2) * Ut b (e1 j).2 := fun a => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [star_mul']; ring
        simp_rw [hfac, ← Finset.sum_mul]
        have hu0 := congrArg (fun M => M (e1 i).1 (e1 j).1) hU01
        have hut := congrArg (fun M => M (e1 i).2 (e1 j).2) hUt1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu0 hut
        rw [hu0, hut]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : e1 i ≠ e1 j := fun h => hij (e1.injective h)
          by_cases h1 : (e1 i).1 = (e1 j).1
          · have h2 : (e1 i).2 ≠ (e1 j).2 := fun h => hne (Prod.ext h1 h)
            simp [hij, h1, h2]
          · simp [hij, h1]
      · ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Fintype.sum_equiv e1 _ (fun p =>
          (U₀ (e2 i).1 p.1 * Ut (e2 i).2 p.2) * star (U₀ (e2 j).1 p.1 * Ut (e2 j).2 p.2)) (fun _ => rfl),
          Fintype.sum_prod_type]
        have hfac : ∀ a, ∑ b, (U₀ (e2 i).1 a * Ut (e2 i).2 b) * star (U₀ (e2 j).1 a * Ut (e2 j).2 b) =
            (U₀ (e2 i).1 a * star (U₀ (e2 j).1 a)) * ∑ b, Ut (e2 i).2 b * star (Ut (e2 j).2 b) := fun a => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [star_mul']; ring
        simp_rw [hfac, ← Finset.sum_mul]
        have hu0 := congrArg (fun M => M (e2 i).1 (e2 j).1) hU02
        have hut := congrArg (fun M => M (e2 i).2 (e2 j).2) hUt2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu0 hut
        rw [hu0, hut]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : e2 i ≠ e2 j := fun h => hij (e2.injective h)
          by_cases h1 : (e2 i).1 = (e2 j).1
          · have h2 : (e2 i).2 ≠ (e2 j).2 := fun h => hne (Prod.ext h1 h)
            simp [hij, h1, h2]
          · simp [hij, h1]
      · intro ⟨g₀, gt⟩
        ext i j
        simp only [Matrix.mul_apply, prodRep, Matrix.of_apply]
        rw [Fintype.sum_equiv e1 _ (fun p =>
          (U₀ (e2 i).1 p.1 * Ut (e2 i).2 p.2) * (φ₀.mat g₀ p.1 (e1 j).1 * φ_tail.mat gt p.2 (e1 j).2)) (fun _ => rfl),
          Fintype.sum_prod_type]
        rw [Fintype.sum_equiv e2 _ (fun p =>
          ((irrRep (G 0) k₀).mat g₀ (e2 i).1 p.1 *
            (piProdRep fun j => irrRep (G' j) (τ_tail j)).mat gt (e2 i).2 p.2) *
          (U₀ p.1 (e1 j).1 * Ut p.2 (e1 j).2)) (fun _ => rfl),
          Fintype.sum_prod_type]
        have hl : ∀ a, ∑ b, (U₀ (e2 i).1 a * Ut (e2 i).2 b) *
            (φ₀.mat g₀ a (e1 j).1 * φ_tail.mat gt b (e1 j).2) =
            (U₀ (e2 i).1 a * φ₀.mat g₀ a (e1 j).1) * ∑ b, Ut (e2 i).2 b * φ_tail.mat gt b (e1 j).2 := fun a => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        have hr : ∀ a, ∑ b, ((irrRep (G 0) k₀).mat g₀ (e2 i).1 a *
            (piProdRep fun j => irrRep (G' j) (τ_tail j)).mat gt (e2 i).2 b) *
            (U₀ a (e1 j).1 * Ut b (e1 j).2) =
            ((irrRep (G 0) k₀).mat g₀ (e2 i).1 a * U₀ a (e1 j).1) *
              ∑ b, (piProdRep fun j => irrRep (G' j) (τ_tail j)).mat gt (e2 i).2 b * Ut b (e1 j).2 := fun a => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hl, hr, ← Finset.sum_mul]
        have hi0 := congrArg (fun M => M (e2 i).1 (e1 j).1) (hU0int g₀)
        have hit := congrArg (fun M => M (e2 i).2 (e1 j).2) (hUtint gt)
        simp only [Matrix.mul_apply] at hi0 hit
        rw [hi0, hit]
    have hreindex : EquivRep
        (prodRep (irrRep (G 0) k₀) (piProdRep fun j => irrRep (G' j) (τ_tail j)))
        ((piProdRep fun j => irrRep (G j) (τ j)).comap splitEquiv.toMonoidHom) := by
      let ρf : ∀ j : Fin (M + 1), URep (G j) := fun j => irrRep (G j) (τ j)
      let ρt : ∀ j : Fin M, URep (G' j) := fun j => irrRep (G' j) (τ_tail j)
      let ef : Fin (piProdRep ρf).dim ≃ (∀ j : Fin (M + 1), Fin (ρf j).dim) :=
        (Fintype.equivFinOfCardEq (by simp [piProdRep, Fintype.card_pi])).symm
      let et : Fin (piProdRep ρt).dim ≃ (∀ j : Fin M, Fin (ρt j).dim) :=
        (Fintype.equivFinOfCardEq (by simp [piProdRep, Fintype.card_pi])).symm
      let ep : Fin (prodRep (irrRep (G 0) k₀) (piProdRep ρt)).dim ≃
          Fin (irrRep (G 0) k₀).dim × Fin (piProdRep ρt).dim := finProdFinEquiv.symm
      let perm : Fin (prodRep (irrRep (G 0) k₀) (piProdRep ρt)).dim ≃ Fin (piProdRep ρf).dim :=
        ep.trans ((Equiv.prodCongr (Equiv.refl _) et).trans
          (({ toFun := fun p j => Fin.cases (motive := fun j => Fin (ρf j).dim) p.1 p.2 j
              invFun := fun f => (f 0, fun j => f j.succ)
              left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext fun _ => rfl)
              right_inv := fun f => funext fun j => Fin.cases rfl (fun _ => rfl) j } :
            Fin (irrRep (G 0) k₀).dim × (∀ j : Fin M, Fin (ρt j).dim) ≃
              (∀ j : Fin (M + 1), Fin (ρf j).dim)).trans ef.symm))
      let P : Matrix (Fin (piProdRep ρf).dim) (Fin (prodRep (irrRep (G 0) k₀) (piProdRep ρt)).dim) ℂ :=
        Matrix.of fun i j => if i = perm j then 1 else 0
      refine ⟨P, ?_, ?_, ?_⟩
      · ext j₁ j₂
        simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (perm j₁)]
        · simp [perm.injective.eq_iff]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · ext i₁ i₂
        simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (perm.symm i₁)]
        · simp [perm.apply_symm_apply]
          by_cases h : i₁ = i₂ <;> simp [h, eq_comm]
        · intro j _ hj
          have hne : i₁ ≠ perm j := fun h => hj (perm.injective (by rw [perm.apply_symm_apply, h]))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ⟨g₀, gt⟩
        ext i j
        simp only [P, Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single (perm.symm i)]
        · rw [Finset.sum_eq_single (perm j)]
          · simp only [perm.apply_symm_apply, ite_true, one_mul, mul_one]
            change (irrRep (G 0) k₀).mat g₀ (ep (perm.symm i)).1 (ep j).1 *
                (∏ j' : Fin M, (ρt j').mat (gt j') (et (ep (perm.symm i)).2 j') (et (ep j).2 j')) =
              ∏ j' : Fin (M + 1), (ρf j').mat ((splitEquiv (g₀, gt)) j') (ef i j') (ef (perm j) j')
            rw [Fin.prod_univ_succ]
            have h0j : ∀ j' : Fin (prodRep (irrRep (G 0) k₀) (piProdRep ρt)).dim,
                ef (perm j') 0 = (ep j').1 := fun j' => by
              simp only [perm, Equiv.trans_apply, Equiv.prodCongr_apply, ef.apply_symm_apply]
              rfl
            have hsj : ∀ (j' : Fin (prodRep (irrRep (G 0) k₀) (piProdRep ρt)).dim) (k : Fin M),
                ef (perm j') k.succ = et (ep j').2 k := fun j' k => by
              simp only [perm, Equiv.trans_apply, Equiv.prodCongr_apply, ef.apply_symm_apply]
              rfl
            have h0 : ef i 0 = (ep (perm.symm i)).1 := by
              rw [← h0j (perm.symm i), perm.apply_symm_apply]
            have hs : ∀ k : Fin M, ef i k.succ = et (ep (perm.symm i)).2 k := fun k => by
              rw [← hsj (perm.symm i) k, perm.apply_symm_apply]
            rw [h0, h0j j]; simp_rw [hs, hsj j]; rfl
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          have hne : i ≠ perm k := fun h => hk (perm.injective (by rw [perm.apply_symm_apply, h]))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨W, hW1, hW2, hWint⟩ := (heqv_prod.trans hprod_step).trans hreindex
    refine ⟨W, hW1, hW2, fun g => ?_⟩
    have hg : g = splitEquiv (splitEquiv.symm g) := (splitEquiv.apply_symm_apply g).symm
    rw [hg]; exact hWint (splitEquiv.symm g)

/-- Direct-product eigenvalue count bound for an arbitrary finite product `∀ j : Fin M, G j`! -/
theorem eigCount_pi_decomp :
    ∀ (M : ℕ) (G : Fin M → Type*) [∀ j, Group (G j)] [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]
      (σ : URep (∀ j : Fin M, G j))
      (a : ∀ j : Fin M, G j → ℝ) (hsym : ∀ j g, a j g⁻¹ = a j g) (thresh : ℝ),
      let Hσ : Matrix (Fin σ.dim) (Fin σ.dim) ℂ :=
        ∑ j : Fin M, ∑ g : G j, (a j g : ℂ) • σ.mat (Pi.mulSingle j g)
      have hHσ : Hσ.IsHermitian :=
        isHermitian_sum Finset.univ _ fun j _ =>
          evalAlg_isHermitian (σ.comap (MonoidHom.mulSingle G j)) (hsym j)
      eigCount hHσ thresh ≤
        Module.finrank ℂ (EndRep σ) *
          ∑ τ : ∀ j : Fin M, Fin (irrCount (G j)),
            ((Finset.univ : Finset (∀ j : Fin M, Fin (irrRep (G j) (τ j)).dim)).filter fun e =>
              ∑ j : Fin M, (evalAlg_isHermitian (irrRep (G j) (τ j)) (hsym j)).eigenvalues (e j) ≤
                thresh).card := by
  intro M G _ _ _ σ a hsym thresh Hσ hHσ
  let D : IsoDecomp σ := Classical.choice (exists_isoDecomp σ)
  let a_tot : (∀ j : Fin M, G j) → ℝ := fun f =>
    ∑ j : Fin M, if ∀ i : Fin M, i ≠ j → f i = 1 then a j (f j) else 0
  have ha_sym : ∀ f, a_tot f⁻¹ = a_tot f := fun f => by
    unfold a_tot
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.inv_apply, inv_eq_one, hsym j]
  have heval_eq : ∀ (ρ : URep (∀ j : Fin M, G j)), evalAlg ρ a_tot =
      ∑ j : Fin M, ∑ g : G j, (a j g : ℂ) • ρ.mat (Pi.mulSingle j g) := by
    intro ρ
    unfold evalAlg a_tot
    simp only [Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hite : ∀ f : ∀ i : Fin M, G i,
        ((if ∀ i : Fin M, i ≠ j → f i = 1 then a j (f j) else 0 : ℝ) : ℂ) • ρ.mat f =
        if ∀ i : Fin M, i ≠ j → f i = 1 then (a j (f j) : ℂ) • ρ.mat f else 0 := fun f => by
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_bij (fun f _ => f j) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      have h1 := (Finset.mem_filter.mp hf₁).2
      have h2 := (Finset.mem_filter.mp hf₂).2
      funext i; by_cases hi : i = j
      · subst hi; exact heq
      · rw [h1 i hi, h2 i hi]
    · intro g _
      refine ⟨Pi.mulSingle j g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
        simp [Pi.mulSingle_eq_of_ne hi]⟩, by simp⟩
    · intro f hf
      have h1 := (Finset.mem_filter.mp hf).2
      have hf_eq : f = Pi.mulSingle j (f j) := by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [Pi.mulSingle_eq_of_ne hi, h1 i hi]
      conv_lhs => rw [hf_eq]
      simp only [Pi.mulSingle_eq_same]
  have h1 : eigCount hHσ thresh = eigCount (evalAlg_isHermitian σ ha_sym) thresh :=
    eigCount_congr hHσ (evalAlg_isHermitian σ ha_sym) (heval_eq σ).symm thresh
  rw [h1, eigCount_evalAlg_isoDecomp σ D ha_sym thresh]
  let τ_of : Fin D.len → (∀ j : Fin M, Fin (irrCount (G j))) :=
    fun k => Classical.choose (piProdRep_irrep_decomp M G (D.irrep k) (D.irred k))
  have hτ_eqv : ∀ k : Fin D.len,
      EquivRep (D.irrep k) (piProdRep fun j => irrRep (G j) (τ_of k j)) :=
    fun k => Classical.choose_spec (piProdRep_irrep_decomp M G (D.irrep k) (D.irred k))
  have hτ_inj : Function.Injective τ_of := by
    intro k₁ k₂ hEq
    by_contra hne
    have h1 := hτ_eqv k₁
    have h2 := hτ_eqv k₂
    rw [hEq] at h1
    exact D.distinct k₁ k₂ hne (h1.trans h2.symm)
  have heig_k : ∀ k : Fin D.len,
      eigCount (evalAlg_isHermitian (D.irrep k) ha_sym) thresh =
      ((Finset.univ : Finset (∀ j : Fin M, Fin (irrRep (G j) (τ_of k j)).dim)).filter fun e =>
        ∑ j : Fin M, (evalAlg_isHermitian (irrRep (G j) (τ_of k j)) (hsym j)).eigenvalues (e j) ≤
          thresh).card := by
    intro k
    let ρk := piProdRep fun j => irrRep (G j) (τ_of k j)
    obtain ⟨U, hU1, hU2, hUint⟩ := hτ_eqv k
    have hdim_eq : (D.irrep k).dim = ρk.dim := (hτ_eqv k).dim_eq
    have hconj : evalAlg (D.irrep k) a_tot = Uᴴ * evalAlg ρk a_tot * U := by
      have hc := (evalAlg_equiv_conj U hU1 hU2 hUint a_tot).symm
      rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, hU1, Matrix.mul_one, ← Matrix.mul_assoc,
        hU1, Matrix.one_mul]
    let Hk := evalAlg_isHermitian ρk ha_sym
    let bVec : Fin ρk.dim → EuclideanSpace ℂ (Fin (D.irrep k).dim) :=
      fun j => WithLp.toLp 2 (Uᴴ *ᵥ (Hk.eigenvectorBasis j).ofLp)
    have horth : Orthonormal ℂ bVec := by
      rw [orthonormal_iff_ite]
      intro j₁ j₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star (Uᴴ *ᵥ (Hk.eigenvectorBasis j₁).ofLp) ⬝ᵥ (Uᴴ *ᵥ (Hk.eigenvectorBasis j₂).ofLp) = _
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, hU2, Matrix.vecMul_one]
      have ho := (orthonormal_iff_ite.mp Hk.eigenvectorBasis.orthonormal) j₁ j₂
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at ho
    let b : OrthonormalBasis (Fin ρk.dim) ℂ (EuclideanSpace ℂ (Fin (D.irrep k).dim)) :=
      OrthonormalBasis.mkOfOrthogonalEqBot horth (by
        rw [Submodule.orthogonal_eq_bot_iff]
        have hd : Module.finrank ℂ (Submodule.span ℂ (Set.range bVec)) =
            Module.finrank ℂ (EuclideanSpace ℂ (Fin (D.irrep k).dim)) := by
          rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, ← hdim_eq]; simp
        exact Submodule.eq_top_of_finrank_eq hd)
    have heig : ∀ j, evalAlg (D.irrep k) a_tot *ᵥ (b j).ofLp = (Hk.eigenvalues j : ℂ) • (b j).ofLp := by
      intro j
      have hb : b j = bVec j := by simp [b, OrthonormalBasis.mkOfOrthogonalEqBot]
      rw [hb]; dsimp only [bVec, WithLp.ofLp_toLp]
      have hmul_j : evalAlg ρk a_tot *ᵥ (Hk.eigenvectorBasis j).ofLp =
          (Hk.eigenvalues j : ℂ) • (Hk.eigenvectorBasis j).ofLp := by
        ext r
        have hr := congr_fun (Hk.mulVec_eigenvectorBasis j) r
        simpa [Pi.smul_apply, Complex.real_smul] using hr
      rw [hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hmul_j, Matrix.mulVec_smul]
    rw [eigCount_eq_card_eigenbasis (evalAlg_isHermitian (D.irrep k) ha_sym) b Hk.eigenvalues heig thresh]
    change eigCount Hk thresh = _
    have h2 : eigCount Hk thresh = eigCount (isHermitian_sum Finset.univ _ fun j _ =>
        evalAlg_isHermitian (ρk.comap (MonoidHom.mulSingle G j)) (hsym j)) thresh :=
      eigCount_congr Hk _ (heval_eq ρk) thresh
    rw [h2]
    exact eigCount_piProdRep (fun j => irrRep (G j) (τ_of k j)) a hsym thresh
  have hmult_le : ∀ k : Fin D.len, D.mult k ≤ Module.finrank ℂ (EndRep σ) := by
    intro k
    rw [D.finrank_end_eq]
    have hsq : D.mult k ≤ D.mult k ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    exact hsq.trans (Finset.single_le_sum (f := fun j => D.mult j ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  calc ∑ k : Fin D.len, D.mult k * eigCount (evalAlg_isHermitian (D.irrep k) ha_sym) thresh
      ≤ ∑ k : Fin D.len, Module.finrank ℂ (EndRep σ) *
          eigCount (evalAlg_isHermitian (D.irrep k) ha_sym) thresh :=
        Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (hmult_le k)
    _ = Module.finrank ℂ (EndRep σ) *
          ∑ k : Fin D.len,
            ((Finset.univ : Finset (∀ j : Fin M, Fin (irrRep (G j) (τ_of k j)).dim)).filter fun e =>
              ∑ j : Fin M, (evalAlg_isHermitian (irrRep (G j) (τ_of k j)) (hsym j)).eigenvalues (e j) ≤
                thresh).card := by
        rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => heig_k k
    _ ≤ Module.finrank ℂ (EndRep σ) *
          ∑ τ : ∀ j : Fin M, Fin (irrCount (G j)),
            ((Finset.univ : Finset (∀ j : Fin M, Fin (irrRep (G j) (τ j)).dim)).filter fun e =>
              ∑ j : Fin M, (evalAlg_isHermitian (irrRep (G j) (τ j)) (hsym j)).eigenvalues (e j) ≤
                thresh).card := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun τ : ∀ j : Fin M, Fin (irrCount (G j)) =>
          ((Finset.univ : Finset (∀ j : Fin M, Fin (irrRep (G j) (τ j)).dim)).filter fun e =>
            ∑ j : Fin M, (evalAlg_isHermitian (irrRep (G j) (τ j)) (hsym j)).eigenvalues (e j) ≤
              thresh).card) (fun k₁ _ k₂ _ h => hτ_inj h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

end URep

end FerroBridge
