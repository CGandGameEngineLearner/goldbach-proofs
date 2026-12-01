import New.Congruences.BrumerStark.HilbertCentralScalars
import Lib.GaloisRep.Main.AttachedRepresentations

/-! # The finite-order Hecke character on the center of the Hilbert eigenform

The scalar action agrees with the good Hecke data on the full idelic
center, including at ramified places. Its triviality on principal ideles
and its infinity type come from the same normalized automorphic vector.
-/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix Filter
open scoped Classical Topology

namespace ERH.DKRibet

private def centralEigenSubgroup {A V : Type*} [CommGroup A] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ A V) (χ : A →* ℂˣ) (f : V) : Subgroup A where
  carrier := {t | ρ t f = (χ t : ℂ) • f}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ρ a f = _ at ha
    change ρ b f = _ at hb
    simp [map_mul, hb, ha, smul_smul, mul_comm]
  inv_mem' {a} ha := by
    change ρ a f = _ at ha
    change ρ a⁻¹ f = _
    rw [Representation.inv_apply_eq_iff]
    simp [ha, smul_smul]

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "I∞" => V → ℝˣ
local notation "If" => (𝔸f F)ˣ
local notation "sc" => GeneralLinearGroup.scalar (Fin 2)

omit [IsTotallyReal F] in
private theorem character_on_ideles {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ ((I∞) × If) M) (f : M) (hf : f ≠ 0)
    (arch : ∀ r : I∞, ρ (r,1) f = (((|∏ v, (r v).val| / ∏ v, (r v).val : ℝ) : ℂ)^k) • f)
    (diag : ∀ r : Fˣ, ρ (fun v ↦ Units.map (realEmb F v).toMonoidHom r, principalIdele r) f = f)
    (U : Subgroup If) (hU : U.IsOpen) (lev : ∀ t ∈ U, ρ (1,t) f = (1 : ℂ) • f)
    (prime : ∀ w : FinPlace F, ¬w.asIdeal ∣ N → ρ (1,hilbertPrimeIdele w) f = ψ w.asIdeal • f)
    (hN : N ≠ ⊥) :
    ∃ χ : ((I∞) × If) →* ℂˣ, χ.ker.IsOpen ∧ (∃ m : ℕ, 0 < m ∧ ∀ z, χ z ^ m = 1) ∧
      (∀ r : Fˣ, χ (fun v ↦ Units.map (realEmb F v).toMonoidHom r, principalIdele r) = 1) ∧
      (∀ w : FinPlace F, ¬ w.asIdeal ∣ N → (χ (1, hilbertPrimeIdele w) : ℂ) = ψ w.asIdeal) ∧
      (∀ r : I∞, (χ (r,1) : ℂ) = (((|∏ v, (r v).val| / ∏ v, (r v).val : ℝ) : ℂ)^k)) ∧
      ∀ r t, ρ (r,t) f = (χ (r,t) : ℂ) • f := by
  obtain ⟨χ,hχ⟩ := exists_character_of_eigenvalues ρ hf
  let χf := χ.comp (MonoidHom.inr (I∞) If)
  let ρf := ρ.comp (MonoidHom.inr (I∞) If)
  let W := centralEigenSubgroup ρf χf f
  have agree (t : If) (c : ℂ) (he : ρf t f = c • f) : t ∈ W := by
    change ρf t f = (χf t : ℂ) • f
    rw [show (χf t : ℂ) = c from hχ (1,t) c he]
    exact he
  have posr (r : I∞) (hr : ∀ v, 0 < (r v).val) : (((|∏ v, (r v).val| / ∏ v, (r v).val : ℝ) : ℂ)^k) = 1 := by
    have h := Finset.prod_pos (s := Finset.univ) fun v _ ↦ hr v
    simp [abs_of_pos h, h.ne']
  have pos (r : Fˣ) (hr : IsTotallyPositive r.val) : ρ (1,principalIdele r) f = (1 : ℂ) • f := by
    let R (v : V) := Units.map (realEmb F v).toMonoidHom r
    have hR := arch R
    rw [posr R (fun v ↦ hr (realEmb F v)), one_smul] at hR
    have hpair : (1, principalIdele r) * (R,1) = (R,principalIdele r) := by simp
    have h := diag r
    change ρ (R,principalIdele r) f = f at h
    rw [← hpair, map_mul, mul_apply_eq_comp, hR] at h
    simpa only [one_smul] using h
  have hW : W = ⊤ := hilbert_idele_subgroup_eq_top
    (Subgroup.isOpen_mono (fun t ht ↦ agree t 1 (lev t ht)) hU)
    (fun r hr ↦ agree _ 1 (pos r hr)) <|
    (Ideal.finite_factors hN).eventually_cofinite_notMem.mono fun w hw ↦ agree _ _ (prime w hw)
  have hfopen : χf.ker.IsOpen := Subgroup.isOpen_mono
    (fun t ht ↦ Units.ext (hχ (1,t) 1 (lev t ht))) hU
  have hχpos (r : I∞) (hr : ∀ v, 0 < (r v).val) : χ (r,1) = 1 :=
    Units.ext ((hχ _ _ (arch r)).trans (posr r hr))
  have hopen : χ.ker.IsOpen := by
    apply χ.ker.isOpen_of_mem_nhds
    have hpos : IsOpen {r : I∞ | ∀ v, 0 < (r v).val} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun v ↦ isOpen_lt continuous_const (by fun_prop)
    filter_upwards [(hpos.prod hfopen).mem_nhds (x := (1,1)) ⟨fun _ ↦ zero_lt_one, χf.ker.one_mem⟩]
      with z hz
    have he : z = (z.1,1) * (1,z.2) := by simp
    change χ z = 1
    rw [he, map_mul, hχpos _ hz.1, one_mul]
    exact hz.2
  have hprim (r : Fˣ) : χ (fun v ↦ Units.map (realEmb F v).toMonoidHom r, principalIdele r) = 1 := Units.ext (hχ _ 1 ((diag r).trans (one_smul ℂ f).symm))
  have : χf.ker.FiniteIndex := finiteIndex_idele_subgroup_of_isOpen _ hfopen
    (fun r hr ↦ Units.ext (hχ _ 1 (pos r hr)))
  refine ⟨χ, hopen, ⟨2 * χf.ker.index, Nat.mul_pos (by decide) (Nat.pos_of_ne_zero χf.ker.index_ne_zero), ?_⟩,
    hprim, fun w hw ↦ hχ _ _ (prime w hw), fun r ↦ hχ _ _ (arch r), ?_⟩
  · rintro ⟨r,t⟩
    have hr : χ (r,1)^2 = 1 := by
      rw [← map_pow, show ((r,1) : (I∞) × If)^2 = (r^2,1) from Prod.ext rfl (one_pow 2)]
      exact hχpos (r^2) (fun v ↦ sq_pos_of_ne_zero (r v).ne_zero)
    have ht : χ (1,t)^χf.ker.index = 1 := by
      change χf t ^ _ = 1
      rw [← map_pow]
      exact χf.ker.pow_index_mem t
    rw [show (r,t) = (r,1) * (1,t) by simp, map_mul, mul_pow, pow_mul, hr, one_pow, one_mul,
      Nat.mul_comm, pow_mul, ht, one_pow]
  · intro r t
    have he : ρ (1,t) f = (χ (1,t) : ℂ) • f := show t ∈ W from hW ▸ Subgroup.mem_top _
    change ρ (r,t) f = (χ (r,t) : ℂ) • f
    rw [show (r,t) = (r,1) * (1,t) by simp, map_mul, mul_apply_eq_comp, he,
        map_smul, arch, smul_smul, map_mul, Units.val_mul, hχ _ _ (arch r), mul_comm]

/-- A finite-order character of the full ideles, trivial on the diagonal,
acts on the original vector. Its value at a good uniformizer is the tame
nebentype, and its real scalar value includes the signs at infinity. -/
theorem hilbertFullGroupValue_idelic_center (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥) :
    ∃ χ : ((I∞) × If) →* ℂˣ, χ.ker.IsOpen ∧ (∃ m : ℕ, 0 < m ∧ ∀ z, χ z ^ m = 1) ∧
      (∀ r : Fˣ, χ (fun v ↦ Units.map (realEmb F v).toMonoidHom r, principalIdele r) = 1) ∧
      (∀ w : FinPlace F, ¬ w.asIdeal ∣ N → (χ (1, hilbertPrimeIdele w) : ℂ) = ψ w.asIdeal) ∧
      (∀ r : I∞, (χ (r,1) : ℂ) = (((|∏ v, (r v).val| / ∏ v, (r v).val : ℝ) : ℂ)^k)) ∧
      ∀ (r : I∞) (t : If) x g, hilbertFullGroupValue H hN (fun v ↦ x v * sc (r v)) (g * sc t) =
        (χ (r,t) : ℂ) * hilbertFullGroupValue H hN x g := by
  let A := (V → GL (Fin 2) ℝ) × G
  let f (x : A) := hilbertFullGroupValue H hN x.1 x.2
  let b : (I∞) →* (V → GL (Fin 2) ℝ) := MonoidHom.pi fun v ↦ (GeneralLinearGroup.scalar (Fin 2)).comp (Pi.evalMonoidHom _ v)
  let ρ := (rightRegular ℂ A ℂ).comp (b.prodMap sc)
  have read (r : I∞) (t : If) (X : V → GL (Fin 2) ℝ) (g : G) :
      (ρ (r,t) f) (X,g) = hilbertFullGroupValue H hN (fun v ↦ X v * sc (r v)) (g * sc t) := rfl
  obtain ⟨x,g,hx⟩ := hilbertFullGroupValue_nonzero H hN
  have hf : f ≠ 0 := fun he ↦ hx (congrFun he (x,g))
  let sig (r : I∞) : ℂ := (((|∏ v, (r v).val| / ∏ v, (r v).val : ℝ) : ℂ)^k)
  have arch (r : I∞) : ρ (r,1) f = sig r • f := by
    funext ⟨X,g⟩
    rw [read, map_one, mul_one]
    exact hilbertFullGroupValue_real_scalar H hN r X g
  have diag (r : Fˣ) :
      ρ (fun v ↦ Units.map (realEmb F v).toMonoidHom r, principalIdele r) f = f := by
    funext ⟨X,g⟩
    rw [read]
    exact hilbertFullGroupValue_principal_scalar H hN r X g
  let U := (hilbertFrameLevel N (![0,1] : Fin 2 → 𝔸f F)).comap sc
  have hU : U.IsOpen := (isOpen_hilbertFrameLevel N hN _).preimage <| by
    apply Continuous.units_map ((Matrix.scalar (Fin 2) : 𝔸f F →+* Matrix (Fin 2) (Fin 2) (𝔸f F)).toMonoidHom)
    exact (continuous_pi fun _ ↦ continuous_id).matrix_diagonal
  have lev (t : If) (ht : t ∈ U) : ρ (1,t) f = (1 : ℂ) • f := by
    rw [one_smul]
    funext ⟨X,g⟩
    rw [read]
    simp only [Pi.one_apply, map_one, mul_one]
    exact hilbertFullGroupValue_level H hN X g (sc t) ht
  have prime (w : FinPlace F) (hw : ¬w.asIdeal ∣ N) : ρ (1,hilbertPrimeIdele w) f = ψ w.asIdeal • f := by
    have hd : sc (hilbertPrimeIdele w) = diagGL ![hilbertPrimeIdele w,hilbertPrimeIdele w] := by
      apply Units.ext
      ext1 i j
      fin_cases i <;> fin_cases j <;> rfl
    funext ⟨X,g⟩
    rw [read, hd]
    simp only [Pi.one_apply, map_one, mul_one]
    exact hilbertFullGroupValue_central H hN w hw X g
  obtain ⟨χ, hχ, hm, hdiag, hgood, hreal, hscalar⟩ :=
    character_on_ideles ρ f hf arch diag U hU lev prime hN
  exact ⟨χ, hχ, hm, hdiag, hgood, hreal, fun r t X g ↦ congrFun (hscalar r t) (X,g)⟩

end ERH.DKRibet
