import Conjectures.LanglandsBridges.V4SlProjectiveAdjointTwistIdentification.Core
import Conjectures.LanglandsBridges.V4SlProjectiveAdjointTwistIdentification.Irred
import Conjectures.LanglandsBridges.V4SlProjectiveAdjointTwistIdentification.Facts

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4SlProjectiveAdjointTwistIdentification : (by
  classical
  exact
    ∀ (k Γ : Type) [Field k] [IsAlgClosed k] [CharZero k]
      [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (n : ℕ),
    let I := Fin n
    let J := Fin (n*n)
    let M := Matrix I I k
    let D := Matrix J J k
    ∀ (e : J ≃ I × I) (ρ : Γ →* Mˣ),
    let pr := QuotientGroup.mk' (Subgroup.center Mˣ)
    let δ := pr.comp ρ
    let Z := Subgroup.centralizer (Set.range δ)
    let A := fun g : Γ => Matrix.of fun i j : J =>
      (ρ g).val (e i).1 (e j).1 * (ρ g⁻¹).val (e j).2 (e i).2
    let red := ∀ N : Submonoid D,
      (∀ U ∈ N, U⁻¹ ∈ N ∧ (U - 1) ^ (n*n) = 0 ∧
        ∀ p : MvPolynomial (J × J) k,
          (∀ g, MvPolynomial.eval (fun ij => A g ij.1 ij.2) p = 0) →
          MvPolynomial.eval (fun ij => U ij.1 ij.2) p = 0) →
      (∀ U ∈ N, ∀ g, A g * U * A g⁻¹ ∈ N) → ∀ U ∈ N, U = 1
    let intertwines := fun (T : Mˣ) (χ : Γ →* kˣ) =>
      ∀ g, T.val * (ρ g).val = (χ g : k) • ((ρ g).val * T.val)
    let twists := {χ : Γ →* kˣ | ∃ T : Mˣ, intertwines T χ}
    2 ≤ n → Continuous (fun g => (ρ g).val) → red → Finite Z →
    (∀ W : Submodule k (I → k),
      (∀ g x, x ∈ W → (ρ g).val.mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ T : M, (∀ g, T * (ρ g).val = (ρ g).val * T) → ∃ c : k, T = c • (1 : M)) ∧
    ∃ Φ : Z →* (Γ →* kˣ), Function.Injective Φ ∧ Set.range Φ = twists ∧
      (∀ z : Z, ∀ T : Mˣ, pr T = z.val → intertwines T (Φ z)) ∧
      twists.Finite ∧ twists.ncard = Nat.card Z ∧ Nat.card Z ≤ n*n ∧
      (∀ χ ∈ twists, Continuous (fun g => (χ g : k)) ∧
        (∀ g, χ g ^ n = 1) ∧ δ.ker ≤ χ.ker) ∧
      (∃ N : Subgroup Γ, N.Normal ∧ IsOpen (N : Set Γ) ∧ N.FiniteIndex ∧
        δ.ker ≤ N ∧ ∀ χ ∈ twists, N ≤ χ.ker) ∧
      ∀ T : Z → Mˣ, (∀ z, pr (T z) = z.val) →
        LinearIndependent k (fun z => (T z).val)) := by
  classical
  intro k Γ _ _ _ _ _ _ _ _ _ n I J M D e ρ pr δ Z A red intertwines twists hn hcont hred hZ
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨hi,hs⟩ := PT.irred k Γ n e ρ hn hcont hred hZ
  obtain ⟨Φ,hΦ,hr,hrep⟩ := PT.identify ρ hs
  have hr' : Set.range Φ = twists := hr
  haveI : Finite Z := hZ
  haveI : Fintype Z := Fintype.ofFinite Z
  have hf : twists.Finite := by
    rw [← hr']
    exact Set.finite_range Φ
  have hl (T : Z → Mˣ) (hT : ∀ z, pr (T z) = z.val) :
      LinearIndependent k (fun z => (T z).val) :=
    PT.independent ρ Φ hΦ T (fun z => hrep z _ (hT z))
  have ht (χ : Γ →* kˣ) (hχ : χ ∈ twists) :
      Continuous (fun g => (χ g : k)) ∧ (∀ g, χ g ^ n = 1) ∧ δ.ker ≤ χ.ker := by
    obtain ⟨T,hT⟩ := hχ
    refine ⟨?_,?_,?_⟩
    · let i : Fin n := ⟨0,by omega⟩
      have ha : Continuous (fun g => T.val * (ρ g).val * (T⁻¹).val * (ρ g⁻¹).val) :=
        ((continuous_const.matrix_mul hcont).matrix_mul continuous_const).matrix_mul
          (hcont.comp continuous_inv)
      apply (ha.matrix_elem i i).congr
      intro g
      have he : T.val * (ρ g).val * (T⁻¹).val * (ρ g⁻¹).val = (χ g : k) • (1 : M) := by
        rw [hT,smul_mul_assoc,smul_mul_assoc,mul_assoc (ρ g).val,Units.mul_inv,mul_one,
          map_inv,Units.mul_inv]
      rw [he,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    · intro g
      have hd := congrArg Matrix.det (hT g)
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
        mul_comm T.val.det] at hd
      have hne := (((ρ g).val.isUnit_iff_isUnit_det.mp (ρ g).isUnit).mul
        (T.val.isUnit_iff_isUnit_det.mp T.isUnit)).ne_zero
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact mul_right_cancel₀ hne (hd.symm.trans (one_mul _).symm)
    · intro g hg
      have he : pr (ρ g) = pr 1 := (show pr (ρ g) = 1 from hg).trans (map_one pr).symm
      obtain ⟨u,hu⟩ := (PT.peq _ _).mp he
      have hc : T.val * (ρ g).val = (ρ g).val * T.val := by
        rw [hu,Units.val_one,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
      change χ g = 1
      apply Units.ext
      exact smul_left_injective k ((ρ g).isUnit.mul T.isUnit).ne_zero
        ((hT g).symm.trans (hc.trans (one_smul k _).symm))
  refine ⟨hi,hs,Φ,hΦ,hr',hrep,hf,?_,?_,ht,
    PT.commonKernel n (by omega) twists δ.ker hf ht,hl⟩
  · rw [← hr']
    exact Set.ncard_range_of_injective hΦ
  · choose T hT using fun z : Z => QuotientGroup.mk'_surjective (Subgroup.center Mˣ) z.val
    simpa [Nat.card_eq_fintype_card, M, I, Module.finrank_matrix] using
      (hl T hT).fintype_card_le_finrank
