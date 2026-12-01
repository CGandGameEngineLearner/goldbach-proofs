import New.Derivatives.Vacuum.CMPrimeTorsion
import New.Derivatives.Vacuum.MarkedCharacterProduct
import Lib.GroupScheme.Tate.CharacterValuationOfEigenbasis
import Lib.GroupScheme.Tate.CpCharacterValuation

/-!
# Physical Equation (5) on CM Abelian Schemes (`erh-17` × `erh-13` Join)

This module joins Team E T8's physical Raynaud prime-kernel construction
(`New.Derivatives.Vacuum.CMPrimeTorsion`, `erh-17`) directly into Team E T8's Tate character
valuation theorem (`Tate.CharacterValuationOfEigenbasis.norm_dlog_character_of_eigenbasis`,
`erh-13`) to prove **literal equation (5) of `h1-full-proof-audit.md` §3** on ANY
`ERH.VacuumDescent.CubicalFibreModel` with a CM-equivariant uniformisation `(u, mark)` and
relative dimension `dim` — for **EVERY** totally real number field `kBase`, **EVERY**
`P : New.Parameters kBase`, **EVERY** stage `s : ℕ`, **EVERY** prime `p` (including `p = 2` and
wild ramified primes!), and **EVERY** CM mark `τ : InfinitePlace (P.E s)`.

## Main results

* `ERH.GeometricSuppliers.HasPhysicalCharacterValuation`: the physical equation (5) predicate on an
  integral CM abelian scheme `A` over `embValRing (p := p)`.
* `ERH.GeometricSuppliers.hasPhysicalCharacterValuation_of_hasMarkedCartierTowerAt`: proves
  `HasPhysicalCharacterValuation p τ A` from `erh-17`'s `HasMarkedCartierTowerAt` + relative
  dimension on ANY `A`.
* `ERH.GeometricSuppliers.exists_physicalCharacterValuation_at_mark`: instantiates on ANY
  `ERH.VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))` with `(u, mark, dim)`.
-/

noncomputable section

namespace ERH.GeometricSuppliers

open AlgebraicGeometry CategoryTheory CommRingCat Finset Matrix MvPowerSeries New NumberField
open ERH.VacuumDescent.CubicalFibreModel
open Tate.FormalInverse Tate.Evaluation Tate.CarryWeightMinimum Tate.CpCharacterValuation
  Tate.ParamsJacobian Fin.NatCast
open scoped Classical

attribute [local instance] ERH.VacuumDescent.CubicalFibreModel.geometricChartAlgebra

/-! ## §1. Small algebra & matrix glue between `erh-17` and `erh-13` -/

section JoinHelpers

variable {p : ℕ} [hp : Fact p.Prime]

/-- `iterR` of a substitution family coming from an algebra endomorphism `f` agrees with
`(f ^ n) (X i)` for every `n ≥ 1`. -/
private lemma iterR_eq_pow_apply {ι R : Type} [Fintype ι] [CommRing R]
    (f : MvPowerSeries ι R →ₐ[R] MvPowerSeries ι R)
    (hsubst : ∀ G, f G = G.subst (fun i ↦ f (X i)))
    (n : ℕ) (hn : 0 < n) (i : ι) :
    iterR (fun j ↦ f (X j)) n i = (f ^ n) (X i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m generalizing i with
  | zero =>
    rw [pow_one, iterR_succ, iterR_zero, ← hsubst (X i)]
  | succ m ih =>
    rw [iterR_succ, ih i, ← hsubst, ← AlgHom.mul_apply, ← pow_succ']

/-- `tame_action_powers` lifted to `iterR` using pure `[Monoid F]` (zero `Field`/`Fintype`
instance comparison in the kernel). -/
private lemma tame_action_iterR {F R ι : Type} [Monoid F] [CommRing R] [Fintype ι]
    (L : F →ₙ* (MvPowerSeries ι R →ₐ[R] MvPowerSeries ι R)) (u : F)
    (hsubst : ∀ G, L u G = G.subst (fun i ↦ L u (X i)))
    {q : ℕ} (hq : 1 < q) (huq : u ^ q = u) (huq1 : u ^ (q - 1) = 1) :
    iterR (fun i ↦ L u (X i)) q = (fun i ↦ L u (X i)) ∧
    iterR (fun i ↦ L u (X i)) (q - 1) = (fun i ↦ L 1 (X i)) := by
  have h1 : 0 < q := by omega
  have h2 : 0 < q - 1 := by omega
  constructor
  · funext i
    rw [iterR_eq_pow_apply (L u) hsubst q h1, New.Raynaud.pow_apply_of_pos L u q h1, huq]
  · funext i
    rw [iterR_eq_pow_apply (L u) hsubst (q - 1) h2, New.Raynaud.pow_apply_of_pos L u (q - 1) h2, huq1]

/-- Finite-field order facts over `[CommRing F]` + `IsField F` (using `CommRing.toMonoid` directly
so the kernel never compares `Ideal.Quotient.field.toMonoid` against `Ideal.Quotient.commRing.toMonoid`). -/
private lemma finiteField_gen_pow_facts {F : Type} [CommRing F] [Finite F] (hfield : IsField F)
    {q : ℕ} (hcard : Nat.card F = q) {u : F} (hu_ord : orderOf u = Nat.card Fˣ) :
    u ≠ 0 ∧ u ^ q = u ∧ u ^ (q - 1) = 1 ∧ (∀ l : ℕ, u ^ l = 1 → (q - 1) ∣ l) := by
  let : Field F := hfield.toField
  let : Fintype F := Fintype.ofFinite F
  have hcard' : Fintype.card F = q := (Nat.card_eq_fintype_card (α := F)).symm.trans hcard
  have hu_ord' : orderOf u = Fintype.card Fˣ := hu_ord.trans (Nat.card_eq_fintype_card (α := Fˣ))
  have hq_units : Fintype.card Fˣ = q - 1 := by rw [Fintype.card_units, hcard']
  have hu_ne : u ≠ 0 := by
    intro h0
    subst h0
    have hpos : 0 < Fintype.card Fˣ := Fintype.card_pos
    rw [orderOf_zero] at hu_ord'
    omega
  refine ⟨hu_ne, ?_, ?_, fun l hl ↦ ?_⟩
  · rw [← hcard']; exact FiniteField.pow_card u
  · rw [← hcard']; exact FiniteField.pow_card_sub_one_eq_one u hu_ne
  · rw [← hq_units, ← hu_ord', orderOf_dvd_iff_pow_eq_one]; exact hl

/-- Opaque `IsAdicComplete` instance on `valRingCp p` (matching `CMPrimeTorsion.geometricChartComplete`). -/
private theorem valRingCp_isAdicComplete (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : New.valRingCp p)}) (New.valRingCp p) := by
  let : New.ThePrime p := ⟨⟩
  exact New.instIsAdicCompleteOCSpanSingletonSetCast (p := p)

/-- Explicit coercion lemma for `geometricChartAlgebra p`. -/
private lemma coe_algebraMap_embValRing_valRingCp [New.PadicPlace p]
    (x : New.embValRing (p := p)) :
    ((algebraMap (New.embValRing (p := p)) (New.valRingCp p) x : New.valRingCp p) : ℂ_[p]) =
      New.ιₚ (x : ℂ) := rfl

/-- `formalOrderPullback` acts on every series as substitution by its coordinate images. -/
private lemma formalOrderPullback_eq_subst {R S D ι : Type} [CommRing R] [CommRing S] [CommRing D]
    [Algebra R D] {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj S A]
    {U : A.left.Opens} {z : ι → Γ(A.left, U)} {Y : New.specOver R (MvPowerSeries ι R) ⟶ A}
    (hY : New.Raynaud.IsFormalScalarChart (O := S) z Y) (b : S) (F : MvPowerSeries ι D) :
    New.Raynaud.formalOrderPullback hY D b F =
      F.subst (fun i ↦ New.Raynaud.formalOrderPullback hY D b (X i)) := by
  have hX : (fun i ↦ New.Raynaud.formalOrderPullback hY D b (X i)) =
      fun i ↦ MvPowerSeries.map (algebraMap R D) (New.Raynaud.parameterValue z (b • Y) i) :=
    funext fun i ↦ New.Raynaud.formalOrderPullback_X hY D b i
  rw [hX]
  exact MvPowerSeries.substAlgHom_apply ((hY.2.2.2 b).choose.map (algebraMap R D)) F

/-- Mapping coefficients from `New.valRingCp p` to `ℂ_[p]` satisfies the `Tate.Evaluation.eval`
sum characterization whenever `HasSum` holds for `e`. -/
private lemma eval_map_eq_of_hasSum {ι : Type} [Fintype ι]
    (e : MvPowerSeries ι (New.valRingCp p) →ₐ[New.valRingCp p] New.valRingCp p)
    (hsum : ∀ H : MvPowerSeries ι (New.valRingCp p),
      HasSum (fun d : ι →₀ ℕ ↦ ((coeff d H : New.valRingCp p) : ℂ_[p]) *
        d.prod (fun i n ↦ (e (X i) : ℂ_[p]) ^ n)) (e H : ℂ_[p]))
    (H : MvPowerSeries ι (New.valRingCp p)) :
    Tate.Evaluation.eval (fun i ↦ (e (X i) : ℂ_[p]))
      (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) H) = (e H : ℂ_[p]) := by
  have h1 : HasSum
      (Tate.Evaluation.term (fun i ↦ (e (X i) : ℂ_[p]))
        (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) H)) (e H : ℂ_[p]) := by
    convert hsum H using 1
    funext d
    simp [Tate.Evaluation.term, coeff_map, New.valRingCp.algebraMap_apply]
  exact h1.tsum_eq

/-- A commuting matrix `A` commutes with every Fourier projector `Tate.CyclicBasis.proj B ζ q j`. -/
private lemma commute_proj_of_commute {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]
    {A B : Matrix ι ι K} (hAB : A * B = B * A) (ζ : K) (q j : ℕ) :
    A * Tate.CyclicBasis.proj B ζ q j = Tate.CyclicBasis.proj B ζ q j * A := by
  have hpow : ∀ n : ℕ, A * B ^ n = B ^ n * A := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc]
  unfold Tate.CyclicBasis.proj
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hpow]

/-- Any multiplicative lift `χ : F →* embValRing` of an injective residue embedding `ι : F →+* k`
carries an element `u` of exact order `n` to a primitive `n`-th root of unity in `ℂ_[p]`. -/
private lemma isPrimitiveRoot_map_chi_gen {F : Type} [CommRing F]
    [New.PadicPlace p] {n : ℕ}
    (ι : F →+* IsLocalRing.ResidueField (New.embValRing (p := p)))
    (hι_inj : Function.Injective ι)
    (χ : MulChar F (New.embValRing (p := p)))
    (hlift : ∀ t, IsLocalRing.residue (New.embValRing (p := p)) (χ t) = ι t)
    {u : F} (hu_pow : u ^ n = 1) (hu_dvd : ∀ l : ℕ, u ^ l = 1 → n ∣ l) :
    IsPrimitiveRoot (New.ιₚ (χ u : ℂ)) n := by
  have hpow_one : (New.ιₚ (χ u : ℂ)) ^ n = 1 := by
    rw [← map_pow]
    have h1 : χ u ^ n = 1 := by rw [← map_pow, hu_pow, map_one]
    have h2 : ((χ u ^ n : New.embValRing (p := p)) : ℂ) = 1 := by rw [h1]; rfl
    have h3 : ((χ u : ℂ) ^ n) = 1 := by simpa only [SubmonoidClass.coe_pow] using h2
    simpa only [map_one] using congrArg New.ιₚ h3
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨hpow_one, fun l hl ↦ ?_⟩
  apply hu_dvd
  have hpow_emb : χ u ^ l = 1 := by
    apply Subtype.ext
    apply New.ιₚ.injective
    have hcoe : ((χ u ^ l : New.embValRing (p := p)) : ℂ) = (χ u : ℂ) ^ l :=
      SubmonoidClass.coe_pow _ _
    rw [hcoe, map_pow, hl]
    exact (map_one New.ιₚ).symm
  have hres := congrArg (IsLocalRing.residue (New.embValRing (p := p))) hpow_emb
  rw [map_pow, map_one, hlift, ← map_pow, ← map_one ι] at hres
  exact hι_inj hres

/-- Jacobian of `mapFam (fun i ↦ formalOrderPullback hY (valRingCp p) b (X i))` equals
`(m b).map (ιₚ.comp embValRing.subtype)`. -/
private lemma jac_mapFam_formalOrderPullback
    {S ι : Type} [CommRing S] [Fintype ι] [New.PadicPlace p]
    {A : Over (Spec (CommRingCat.of (New.embValRing (p := p))))}
    [AddObj A] [ModuleObj S A]
    {U : A.left.Opens} {z : ι → Γ(A.left, U)}
    {Y : New.specOver (New.embValRing (p := p))
      (MvPowerSeries ι (New.embValRing (p := p))) ⟶ A}
    {m : S → Matrix ι ι (New.embValRing (p := p))}
    (chart : New.IsLieChart A (𝟙 _) U z m)
    (hY : New.Raynaud.IsFormalScalarChart (O := S) z Y)
    (b : S) :
    letI := geometricChartAlgebra p
    Tate.FormalInverse.jac
      (mapFam (p := p) (fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) b (X i))) =
      (m b).map (New.ιₚ.comp (New.embValRing (p := p)).subtype) := by
  let := geometricChartAlgebra p
  ext i j
  simp only [Tate.FormalInverse.jac, mapFam, coeff_map, Matrix.map_apply,
    New.Raynaud.formalOrderPullback_X, New.Raynaud.coeff_scalar_parameter chart hY]
  rfl

omit hp in
/-- Agreement of `CarryWeight.radius` between `rowCost d_row ram` and `Fin r`-indexed costs. -/
private lemma carryWeight_radius_rowCost_eq {r : ℕ+} {ram : ℕ}
    (c : ℕ → ℕ) (k : Fin (r : ℕ)) :
    New.CarryWeight.radius p (r : ℕ) (rowCost (fun n ↦ if n < (r : ℕ) then c n else 0) ram) k.val =
      New.CarryWeight.radius p (r : ℕ) (fun n ↦ (c ((n : Fin r).val) : ℚ) / (ram : ℚ)) k.val := by
  unfold New.CarryWeight.radius
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hlt : (k.val + j + 1) % (r : ℕ) < (r : ℕ) := Nat.mod_lt _ r.pos
  dsimp only [rowCost]
  rw [ite_eq_left hlt]
  have hfin : (((k.val + j + 1) % (r : ℕ) : ℕ) : Fin r).val = (k.val + j + 1) % (r : ℕ) := by
    simp [Fin.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hfin]

/-- Pure power-series & matrix wrapper around
`Tate.CharacterValuationOfEigenbasis.norm_dlog_character_of_eigenbasis` over `ℂ_[p]` with
`valRingCp p` integral series and `𝒩 = {jac Sπ}`, isolated from scheme-level contexts. -/
private theorem norm_dlog_character_Cp_of_eigenbasis
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {h ram : ℕ} (hh : 0 < h) (hram : 0 < ram) {d_row : ℕ → ℕ}
    {Sε_D Sπ_D Sp_D : ι → MvPowerSeries ι (New.valRingCp p)}
    (hSε0 : ∀ i, constantCoeff (Sε_D i) = 0)
    (hSπ0 : ∀ i, constantCoeff (Sπ_D i) = 0)
    (hSp0 : ∀ i, constantCoeff (Sp_D i) = 0)
    (hεq_D : iterR Sε_D (p ^ h) = Sε_D)
    (hπε_D : ∀ i, (Sπ_D i).subst Sε_D = (Sε_D i).subst Sπ_D)
    (hpε_D : ∀ i, (Sp_D i).subst Sε_D = (Sε_D i).subst Sp_D)
    (hpπ_D : ∀ i, (Sp_D i).subst Sπ_D = (Sπ_D i).subst Sp_D)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (mapFam Sp_D i) =
      if j = i then (p : ℂ_[p]) else 0)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    {H : Fin h → MvPowerSeries ι (New.valRingCp p)}
    (hH0 : ∀ s, constantCoeff (H s) = 0)
    (hhom : ∀ s : Fin h, (mapFam H s).subst (mapFam Sε_D) = C (ζ ^ p ^ (s : ℕ)) * mapFam H s)
    {V : Matrix ι κ ℂ_[p]} {W : Matrix κ ι ℂ_[p]}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)} {θ : κ → ℂ_[p]}
    (hεV : jac (mapFam Sε_D) * V =
      V * Matrix.diagonal (Tate.EigenbasisFacts.eig ζ (fun s : Fin h ↦ p ^ (s : ℕ)) lab))
    (hπV : jac (mapFam Sπ_D) * V = V * Matrix.diagonal θ)
    (hcard : ∀ s : Fin h, (Finset.univ.filter fun k ↦ lab k = some s).card = d_row s)
    (hθ : ∀ k, lab k ≠ none → ‖θ k‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {M_π : Matrix ι ι (New.valRingCp p)}
    (hM_π : jac (mapFam Sπ_D) = M_π.map (algebraMap (New.valRingCp p) ℂ_[p]))
    (hK1_D : ∀ ℓ : ι → New.valRingCp p, ∃ (c : Fin h → New.valRingCp p) (t : ι → New.valRingCp p),
      ℓ = (∑ s, c s • fun j ↦ coeff (Finsupp.single j 1) (H s)) + t ᵥ* M_π)
    {G_ser : MvPowerSeries ι (New.valRingCp p)}
    (hG0 : constantCoeff G_ser = 1)
    (hGp : (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G_ser).subst (mapFam Sp_D) =
      MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G_ser ^ p)
    {ξ : ι → ℂ_[p]} (hξ : ∀ z, ‖ξ z‖ < 1)
    (hξπ : ∀ i, eval ξ (mapFam Sπ_D i) = 0)
    (hξε : ∀ i, eval ξ (Tate.LimitEndomorphism.iter (mapFam Sε_D) (p ^ h - 1) i) = ξ i)
    (hxs : ∀ s : Fin h, 0 < d_row s → ‖eval ξ (mapFam H s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d_row ram) (s : ℕ) : ℚ) : ℝ)))
    {ζp : ℂ_[p]} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1)
    (hχξ : eval ξ (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G_ser) = ζp)
    (k : κ) (s : Fin h) (hk : lab k = some s) :
    ‖∑ z, coeff (Finsupp.single z 1)
        (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G_ser) * V z k‖ =
      ‖∑ z, coeff (Finsupp.single z 1) (mapFam H s) * V z k‖ *
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d_row ram) (s : ℕ) : ℚ) : ℝ))) := by
  obtain ⟨ϖ, hϖ⟩ := exists_varpi p
  obtain ⟨π0, hπ0⟩ := exists_pi0 p hram
  have hεq : Tate.LimitEndomorphism.iter (mapFam Sε_D) (p ^ h) = mapFam Sε_D := by
    rw [← iter_mapFam hSε0, hεq_D]
  have hθ' : ∀ k, lab k ≠ none → ‖θ k‖ = ‖π0‖ := fun k hk ↦ (hθ k hk).trans hπ0.symm
  have hK1 : ∀ ℓ : ι → ℂ_[p], (∀ z, ‖ℓ z‖ ≤ 1) →
      ∃ c_vec : Fin h → ℂ_[p], (∀ s', ‖c_vec s'‖ ≤ 1) ∧
      ∃ (m_n : ℕ) (n_mat : Fin m_n → Matrix ι ι ℂ_[p]) (ℓs : Fin m_n → ι → ℂ_[p]),
        (∀ j_idx, n_mat j_idx ∈ ({jac (mapFam Sπ_D)} : Set (Matrix ι ι ℂ_[p]))) ∧
        (∀ j_idx z, ‖ℓs j_idx z‖ ≤ 1) ∧
        ℓ = ∑ s', c_vec s' • grad (mapFam H s') + ∑ j_idx, ℓs j_idx ᵥ* n_mat j_idx := by
    intro ℓ hℓ
    let ℓ_D : ι → New.valRingCp p := fun z ↦ ⟨ℓ z, New.mem_valRingCp.2 (hℓ z)⟩
    obtain ⟨c_D, t_D, h_eq⟩ := hK1_D ℓ_D
    refine ⟨fun s' ↦ (c_D s' : ℂ_[p]), fun s' ↦ New.mem_valRingCp.1 (c_D s').2,
      1, fun _ ↦ jac (mapFam Sπ_D), fun _ z ↦ (t_D z : ℂ_[p]),
      fun _ ↦ Set.mem_singleton _, fun _ z ↦ New.mem_valRingCp.1 (t_D z).2, ?_⟩
    funext z
    have hz : ℓ z = (New.valRingCp p).subtype (ℓ_D z) := rfl
    rw [hz, h_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, hM_π, Matrix.map_apply,
      grad, mapFam, coeff_map, New.valRingCp.algebraMap_apply, map_add, map_sum, map_mul]
    rfl
  have hK2 : ∀ n_mat ∈ ({jac (mapFam Sπ_D)} : Set (Matrix ι ι ℂ_[p])), ∀ s' : Fin h,
      ∃ B_mat : Matrix ι ι ℂ_[p], (∀ i j, ‖B_mat i j‖ ≤ 1) ∧
      n_mat * Tate.CyclicBasis.proj (jac (mapFam Sε_D)) ζ (p ^ h) (p ^ (s' : ℕ)) =
        B_mat * Tate.CyclicBasis.proj (jac (mapFam Sε_D)) ζ (p ^ h) (p ^ (s' : ℕ)) *
          jac (mapFam Sπ_D) := by
    rintro n_mat rfl s'
    refine ⟨1, fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij], ?_⟩
    rw [Matrix.one_mul]
    have hcomm_jac : jac (mapFam Sπ_D) * jac (mapFam Sε_D) =
        jac (mapFam Sε_D) * jac (mapFam Sπ_D) := by
      have h1 : jac (fun i ↦ (mapFam Sπ_D i).subst (mapFam Sε_D)) =
          jac (mapFam Sπ_D) * jac (mapFam Sε_D) :=
        jac_subst (fun i ↦ constantCoeff_map_eq_zero (hSπ0 i))
          (fun i ↦ constantCoeff_map_eq_zero (hSε0 i))
      have h2 : jac (fun i ↦ (mapFam Sε_D i).subst (mapFam Sπ_D)) =
          jac (mapFam Sε_D) * jac (mapFam Sπ_D) :=
        jac_subst (fun i ↦ constantCoeff_map_eq_zero (hSε0 i))
          (fun i ↦ constantCoeff_map_eq_zero (hSπ0 i))
      rw [← h1, ← h2]
      congr 1
      funext i
      exact subst_mapFam_comm hSε0 hSπ0 hπε_D i
    exact commute_proj_of_commute hcomm_jac ζ (p ^ h) (p ^ (s' : ℕ))
  exact Tate.CharacterValuationOfEigenbasis.norm_dlog_character_of_eigenbasis
    (p := p) (h := h) (ram := ram) (d := d_row) hh hram (norm_p p) hϖ hπ0
    (fun i _ ↦ norm_coeff_map_le_one (Sε_D i) _) (fun i ↦ constantCoeff_map_eq_zero (hSε0 i))
    (fun i _ ↦ norm_coeff_map_le_one (Sπ_D i) _) (fun i ↦ constantCoeff_map_eq_zero (hSπ0 i))
    (fun i _ ↦ norm_coeff_map_le_one (Sp_D i) _) (fun i ↦ constantCoeff_map_eq_zero (hSp0 i))
    hεq (subst_mapFam_comm hSε0 hSπ0 hπε_D) (subst_mapFam_comm hSε0 hSp0 hpε_D)
    (subst_mapFam_comm hSπ0 hSp0 hpπ_D) hSplin hζ
    (fun s' _ ↦ norm_coeff_map_le_one (H s') _) (fun s' ↦ constantCoeff_map_eq_zero (hH0 s'))
    hhom hVW hWV hεV hπV hcard hθ' hK1 hK2
    (fun _ ↦ norm_coeff_map_le_one G_ser _) (constantCoeff_map_eq_one hG0) hGp
    hξ hξπ hξε hxs hζp1 hζpp hχξ k s hk

end JoinHelpers

/-! ## §2. Main Physical Equation (5) Theorem on Any `HasMarkedCartierTowerAt` & `CubicalFibreModel` -/

section PhysicalEq5

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase} {s : ℕ}

/-- **Physical Equation (5) predicate on an integral CM abelian scheme `A` over `embValRing (p := p)`:**
packages an étale Lie chart `(U, z, m, D)`, formal scalar chart `(Y, hY)`, Cartier torsion tower `T`,
integral formal character series `χ_ser : MvPowerSeries (Fin d) (New.valRingCp p)` representing `T`
on `Y` with `constantCoeff χ_ser = 1` and `formalOrderPullback hY (valRingCp p) p χ_ser = χ_ser ^ p`,
and primitive marked tangent columns `v : InfinitePlace (P.E s) → Fin d → embValRing (p := p)`
satisfying **literal equation (5) of `h1-full-proof-audit.md` §3** at EVERY mark `l` lying on
Frobenius row `k` above `w = placeOfEmb (ιₚ ∘ Φ τ)` (and in particular at `l = τ`, `k = 0`). -/
def HasPhysicalCharacterValuation (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (τ : InfinitePlace (P.E s))
    (A : Over (Spec (CommRingCat.of (New.embValRing (p := p)))))
    [AddObj A] [ModuleObj (𝓞 (P.E s)) A] : Prop :=
  let R := New.embValRing (p := p)
  let w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
  let d := Fintype.card (InfinitePlace (P.E s))
  let r : ℕ := w.asIdeal.inertiaDeg ℤ
  let ram : ℕ := w.asIdeal.ramificationIdx ℤ
  let d_row (n : ℕ) : ℕ :=
    if n < r then
      (Finset.univ.filter fun l : InfinitePlace (P.E s) ↦
        ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l) a =
          reducedCMEmbedding p (New.Φ τ) a ^ p ^ n).card
    else 0
  ∃ (U : A.left.Opens) (z : Fin d → Γ(A.left, U)) (m : 𝓞 (P.E s) → Matrix (Fin d) (Fin d) R)
    (D : (InfinitePlace (P.E s) × Unit → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (Y : New.specOver R (MvPowerSeries (Fin d) R) ⟶ A)
    (Ψ : AddChar (New.specOver R ℂ ⟶ A) ℂ)
    (T : New.Raynaud.CartierTorsionTower (S := 𝓞 (P.E s)) R A p Ψ)
    (χ_ser : MvPowerSeries (Fin d) (New.valRingCp p))
    (v : InfinitePlace (P.E s) → Fin d → R),
    New.IsLieChart A (𝟙 _) U z m ∧
    (∃ hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y,
      letI := geometricChartAlgebra p
      MvPowerSeries.constantCoeff χ_ser = 1 ∧
      T.RepresentsCharacterSeries
        (New.specOver.map
          (New.Raynaud.CartierTorsionTower.chartCoefficientMap (O := R) (D := New.valRingCp p)) ≫ Y)
        χ_ser ∧
      New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) χ_ser = χ_ser ^ p) ∧
    (∀ l : InfinitePlace (P.E s), ∃ (i : Fin d) (c : ℂ),
      v l i = 1 ∧ c ≠ 0 ∧ D (Pi.single (l, ()) c) = (algebraMap R ℂ) ∘ v l) ∧
    (∀ (l : InfinitePlace (P.E s)) (k : ℕ), k < r →
      (∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l) a =
        reducedCMEmbedding p (New.Φ τ) a ^ p ^ k) →
      ‖∑ i : Fin d, MvPowerSeries.coeff (Finsupp.single i 1)
          (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ_ser) *
          New.ιₚ (v l i : ℂ)‖ =
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p r (rowCost d_row ram) k : ℚ) : ℝ)))) ∧
    ‖∑ i : Fin d, MvPowerSeries.coeff (Finsupp.single i 1)
        (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ_ser) *
        New.ιₚ (v τ i : ℂ)‖ =
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
        ((New.CarryWeight.radius p r (rowCost d_row ram) 0 : ℚ) : ℝ)))

private theorem eq5_series_splin
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Over (Spec (CommRingCat.of (New.embValRing (p := p))))}
    [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {U : A.left.Opens} {z : ι → Γ(A.left, U)}
    {m : 𝓞 (P.E s) → Matrix ι ι (New.embValRing (p := p))}
    (chart : New.IsLieChart A (𝟙 _) U z m)
    {Y : New.specOver (New.embValRing (p := p))
      (MvPowerSeries ι (New.embValRing (p := p))) ⟶ A}
    (hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    (i j' : ι) :
    coeff (Finsupp.single j' 1)
      (mapFam (p := p) (fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) (X i)) i) =
      if j' = i then (p : ℂ_[p]) else 0 := by
  have hmat := congrFun (congrFun (New.Raynaud.scalar_nat_jacobian chart hY (New.valRingCp p) p) i) j'
  dsimp only [mapFam]
  rw [coeff_map, hmat, Matrix.natCast_apply]
  by_cases hji : j' = i
  · subst hji; simp
  · simp [hji, Ne.symm hji]

private lemma quot_gen_pow_facts {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (τ : InfinitePlace (P.E s)) {r : ℕ+} {a_gen : 𝓞 (P.E s)}
    (hcard : Fintype.card (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal) = p ^ (r : ℕ))
    (ha_ord : orderOf (Ideal.Quotient.mk (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal a_gen) =
      Fintype.card (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)ˣ) :
    let w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    let u_gen : 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal a_gen
    u_gen ≠ 0 ∧ u_gen ^ (p ^ (r : ℕ)) = u_gen ∧ u_gen ^ (p ^ (r : ℕ) - 1) = 1 ∧
      ∀ l : ℕ, u_gen ^ l = 1 → (p ^ (r : ℕ) - 1) ∣ l := by
  let w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
  exact finiteField_gen_pow_facts
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient w.asIdeal |>.1 w.isMaximal)
    (Nat.card_eq_fintype_card.trans hcard) (ha_ord.trans Nat.card_eq_fintype_card.symm)

private theorem eq5_series_identities_part1a
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (τ : InfinitePlace (P.E s))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Over (Spec (CommRingCat.of (New.embValRing (p := p))))}
    [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {B : CommAlgCat (New.embValRing (p := p))}
    {j : New.specOver (New.embValRing (p := p)) B ⟶ A}
    {r : ℕ+}
    {χ_fund : MulChar (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)
      (New.embValRing (p := p))}
    {x : Fin r → B}
    (hcard : Fintype.card (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal) = p ^ (r : ℕ))
    {U : A.left.Opens} {z : ι → Γ(A.left, U)}
    {Y : New.specOver (New.embValRing (p := p))
      (MvPowerSeries ι (New.embValRing (p := p))) ⟶ A}
    (hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {L : (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal) →ₙ*
      (MvPowerSeries ι (New.valRingCp p) →ₐ[New.valRingCp p]
        MvPowerSeries ι (New.valRingCp p))}
    {H : Fin r → MvPowerSeries ι (New.valRingCp p)}
    (family : IsTameKernelLiftFamily (New.Φ τ) χ_fund x j hY L H)
    {a_gen π_unif : 𝓞 (P.E s)}
    (ha_ord : orderOf (Ideal.Quotient.mk (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal a_gen) =
      Fintype.card (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)ˣ) :
    let w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    let u_gen : 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal a_gen
    let Sε_D := fun i ↦ L u_gen (X i)
    let Sπ_D := fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) π_unif (X i)
    let Sp_D := fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) (X i)
    (∀ i, constantCoeff (Sε_D i) = 0) ∧
    (∀ i, constantCoeff (Sπ_D i) = 0) ∧
    (∀ i, constantCoeff (Sp_D i) = 0) ∧
    iterR Sε_D (p ^ (r : ℕ)) = Sε_D ∧
    iterR Sε_D (p ^ (r : ℕ) - 1) = (fun i ↦ L 1 (X i)) := by
  intro w u_gen Sε_D Sπ_D Sp_D
  have : IsAdicComplete (Ideal.span {(p : New.valRingCp p)}) (New.valRingCp p) :=
    valRingCp_isAdicComplete p
  obtain ⟨_, huq, huq1, _⟩ := quot_gen_pow_facts τ hcard ha_ord
  have hSε_D0 : ∀ i, constantCoeff (Sε_D i) = 0 := fun i ↦
    family.1.center (hY := hY) (p := p) (w := w) u_gen i
  have hL_subst : ∀ F, L u_gen F = F.subst Sε_D := fun F ↦
    family.1.substitution (hY := hY) (p := p) (w := w) u_gen F
  have htame_iter := tame_action_iterR L u_gen hL_subst (one_lt_pow₀ hp.out.one_lt r.pos.ne') huq huq1
  exact ⟨hSε_D0,
    fun i ↦ New.Raynaud.formalOrderPullback_center hY (New.valRingCp p) π_unif i,
    fun i ↦ New.Raynaud.formalOrderPullback_center hY (New.valRingCp p) (p : 𝓞 (P.E s)) i,
    htame_iter.1, htame_iter.2⟩

private theorem eq5_series_identities_part1
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (τ : InfinitePlace (P.E s))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Over (Spec (CommRingCat.of (New.embValRing (p := p))))}
    [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {B : CommAlgCat (New.embValRing (p := p))}
    {j : New.specOver (New.embValRing (p := p)) B ⟶ A}
    {r : ℕ+}
    {χ_fund : MulChar (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)
      (New.embValRing (p := p))}
    {x : Fin r → B}
    (hcard : Fintype.card (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal) = p ^ (r : ℕ))
    {U : A.left.Opens} {z : ι → Γ(A.left, U)}
    {m : 𝓞 (P.E s) → Matrix ι ι (New.embValRing (p := p))}
    (chart : New.IsLieChart A (𝟙 _) U z m)
    {Y : New.specOver (New.embValRing (p := p))
      (MvPowerSeries ι (New.embValRing (p := p))) ⟶ A}
    (hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {L : (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal) →ₙ*
      (MvPowerSeries ι (New.valRingCp p) →ₐ[New.valRingCp p]
        MvPowerSeries ι (New.valRingCp p))}
    {H : Fin r → MvPowerSeries ι (New.valRingCp p)}
    (family : IsTameKernelLiftFamily (New.Φ τ) χ_fund x j hY L H)
    {a_gen π_unif : 𝓞 (P.E s)}
    (ha_ord : orderOf (Ideal.Quotient.mk (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal a_gen) =
      Fintype.card (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)ˣ) :
    let w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    let u_gen : 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal a_gen
    let Sε_D := fun i ↦ L u_gen (X i)
    let Sπ_D := fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) π_unif (X i)
    let Sp_D := fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) (X i)
    (∀ i, constantCoeff (Sε_D i) = 0) ∧
    (∀ i, constantCoeff (Sπ_D i) = 0) ∧
    (∀ i, constantCoeff (Sp_D i) = 0) ∧
    iterR Sε_D (p ^ (r : ℕ)) = Sε_D ∧
    iterR Sε_D (p ^ (r : ℕ) - 1) = (fun i ↦ L 1 (X i)) ∧
    (∀ i, (Sπ_D i).subst Sε_D = (Sε_D i).subst Sπ_D) ∧
    (∀ i, (Sp_D i).subst Sε_D = (Sε_D i).subst Sp_D) ∧
    (∀ i, (Sp_D i).subst Sπ_D = (Sπ_D i).subst Sp_D) ∧
    (∀ i j', coeff (Finsupp.single j' 1) (mapFam Sp_D i) = if j' = i then (p : ℂ_[p]) else 0) := by
  intro w u_gen Sε_D Sπ_D Sp_D
  obtain ⟨h1, h2, h3, h4, h5⟩ := eq5_series_identities_part1a τ hcard hY family ha_ord
  have : IsAdicComplete (Ideal.span {(p : New.valRingCp p)}) (New.valRingCp p) :=
    valRingCp_isAdicComplete p
  have hL_subst : ∀ F, L u_gen F = F.subst Sε_D := fun F ↦
    family.1.substitution (hY := hY) (p := p) (w := w) u_gen F
  refine ⟨h1, h2, h3, h4, h5,
    fun i ↦ by
      rw [← hL_subst, ← formalOrderPullback_eq_subst hY π_unif]
      have h := AlgHom.congr_fun (family.1.1 u_gen π_unif).eq (X i)
      simpa only [AlgHom.mul_apply] using h,
    fun i ↦ by
      rw [← hL_subst, ← formalOrderPullback_eq_subst hY (p : 𝓞 (P.E s))]
      have h := AlgHom.congr_fun (family.1.1 u_gen (p : 𝓞 (P.E s))).eq (X i)
      simpa only [AlgHom.mul_apply] using h,
    fun i ↦ by
      rw [← formalOrderPullback_eq_subst hY π_unif, ← formalOrderPullback_eq_subst hY (p : 𝓞 (P.E s))]
      have h := AlgHom.congr_fun ((Commute.all π_unif (p : 𝓞 (P.E s))).map
        (New.Raynaud.formalOrderPullback hY (New.valRingCp p))).eq (X i)
      simpa only [AlgHom.mul_apply] using h,
    fun i j' ↦ eq5_series_splin chart hY i j'⟩

/-- Part A of the unpacked `erh-17` × `erh-13` join: series commutation, linearity, homogeneity,
and simultaneous eigenbasis identities for `Sε_D, Sπ_D, Sp_D`. -/
private theorem eq5_series_identities
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (τ : InfinitePlace (P.E s))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Over (Spec (CommRingCat.of (New.embValRing (p := p))))}
    [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {B : CommAlgCat (New.embValRing (p := p))}
    {j : New.specOver (New.embValRing (p := p)) B ⟶ A}
    {r : ℕ+}
    {χ_fund : MulChar (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)
      (New.embValRing (p := p))}
    {x : Fin r → B}
    (hcard : Fintype.card (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal) = p ^ (r : ℕ))
    (hlift : ∀ u, IsLocalRing.residue (New.embValRing (p := p)) (χ_fund u) = cmPrimeResidue p (New.Φ τ) u)
    {U : A.left.Opens} {z : ι → Γ(A.left, U)}
    {m : 𝓞 (P.E s) → Matrix ι ι (New.embValRing (p := p))}
    (chart : New.IsLieChart A (𝟙 _) U z m)
    {Y : New.specOver (New.embValRing (p := p))
      (MvPowerSeries ι (New.embValRing (p := p))) ⟶ A}
    (hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {L : (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal) →ₙ*
      (MvPowerSeries ι (New.valRingCp p) →ₐ[New.valRingCp p]
        MvPowerSeries ι (New.valRingCp p))}
    {H : Fin r → MvPowerSeries ι (New.valRingCp p)}
    (family : IsTameKernelLiftFamily (New.Φ τ) χ_fund x j hY L H)
    {a_gen π_unif : 𝓞 (P.E s)}
    (ha_ord : orderOf (Ideal.Quotient.mk (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal a_gen) =
      Fintype.card (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)ˣ) :
    let w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    let u_gen : 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal a_gen
    let Sε_D := fun i ↦ L u_gen (X i)
    let Sπ_D := fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) π_unif (X i)
    let Sp_D := fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) (X i)
    (∀ i, constantCoeff (Sε_D i) = 0) ∧
    (∀ i, constantCoeff (Sπ_D i) = 0) ∧
    (∀ i, constantCoeff (Sp_D i) = 0) ∧
    iterR Sε_D (p ^ (r : ℕ)) = Sε_D ∧
    iterR Sε_D (p ^ (r : ℕ) - 1) = (fun i ↦ L 1 (X i)) ∧
    (∀ i, (Sπ_D i).subst Sε_D = (Sε_D i).subst Sπ_D) ∧
    (∀ i, (Sp_D i).subst Sε_D = (Sε_D i).subst Sp_D) ∧
    (∀ i, (Sp_D i).subst Sπ_D = (Sπ_D i).subst Sp_D) ∧
    (∀ i j', coeff (Finsupp.single j' 1) (mapFam Sp_D i) = if j' = i then (p : ℂ_[p]) else 0) ∧
    IsPrimitiveRoot (New.ιₚ (χ_fund u_gen : ℂ)) (p ^ (r : ℕ) - 1) ∧
    (∀ k' : Fin (r : ℕ), (mapFam H k').subst (mapFam Sε_D) =
      C (New.ιₚ (χ_fund u_gen : ℂ) ^ p ^ (k' : ℕ)) * mapFam H k') ∧
    jac (mapFam Sπ_D) = (m π_unif).map (New.ιₚ.comp (New.embValRing (p := p)).subtype) ∧
    jac (mapFam Sπ_D) =
      ((m π_unif).map (algebraMap (New.embValRing (p := p)) (New.valRingCp p))).map
        (algebraMap (New.valRingCp p) ℂ_[p]) ∧
    jac (mapFam Sε_D) = Matrix.of (fun i j' ↦
      ((coeff (Finsupp.single j' 1) (L u_gen (X i)) : New.valRingCp p) : ℂ_[p])) := by
  intro w u_gen Sε_D Sπ_D Sp_D
  obtain ⟨hSε_D0, hSπ_D0, hSp_D0, hεq, hεqm1, hπε, hpε, hpπ, hSplin⟩ :=
    eq5_series_identities_part1 τ hcard chart hY family ha_ord
  have : IsAdicComplete (Ideal.span {(p : New.valRingCp p)}) (New.valRingCp p) :=
    valRingCp_isAdicComplete p
  obtain ⟨_, _, huq1, hudvd⟩ := quot_gen_pow_facts τ hcard ha_ord
  have hL_subst : ∀ F, L u_gen F = F.subst Sε_D := fun F ↦
    family.1.substitution (hY := hY) (p := p) (w := w) u_gen F
  have hjac_Sπ : jac (mapFam Sπ_D) = (m π_unif).map (New.ιₚ.comp (New.embValRing (p := p)).subtype) :=
    jac_mapFam_formalOrderPullback chart hY π_unif
  refine ⟨hSε_D0, hSπ_D0, hSp_D0, hεq, hεqm1, hπε, hpε, hpπ, hSplin,
    isPrimitiveRoot_map_chi_gen (cmPrimeResidue p (New.Φ τ)) (cmPrimeResidue p (New.Φ τ)).injective
      χ_fund hlift huq1 hudvd,
    fun k' ↦ by
      dsimp only [mapFam]
      rw [← map_subst_mapFam hSε_D0, ← hL_subst, family.2.2.1 k' u_gen,
        MvPowerSeries.smul_eq_C_mul, map_mul, map_C]
      congr 2
      have hpow : (χ_fund ^ p ^ (k' : ℕ)) u_gen = χ_fund u_gen ^ p ^ (k' : ℕ) :=
        MulChar.pow_apply' χ_fund (pow_ne_zero _ hp.out.ne_zero) u_gen
      rw [hpow, map_pow, map_pow, New.valRingCp.algebraMap_apply,
        coe_algebraMap_embValRing_valRingCp],
    hjac_Sπ,
    by
      rw [hjac_Sπ, Matrix.map_map]
      ext i j'
      simp only [Matrix.map_apply, RingHom.comp_apply]
      rfl,
    by ext i j'; simp [jac, mapFam, Sε_D, coeff_map, New.valRingCp.algebraMap_apply]⟩

/-- Unpacked evaluation step: derives literal equation (5) on every marked column `l` above
`w = placeOfEmb (ιₚ ∘ Φ τ)` from the unpacked chart, tame lift family, eigenbasis, and geometric
kernel evaluation data, avoiding transparent `let`-expansion in the kernel. -/
private theorem eq5_of_unpacked_chart
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (τ : InfinitePlace (P.E s))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Over (Spec (CommRingCat.of (New.embValRing (p := p))))}
    [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {B : CommAlgCat (New.embValRing (p := p))}
    {j : New.specOver (New.embValRing (p := p)) B ⟶ A}
    [AddObj (New.specOver (New.embValRing (p := p)) B)]
    [ModuleObj (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)
      (New.specOver (New.embValRing (p := p)) B)]
    {r : ℕ+}
    {χ_fund : MulChar (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)
      (New.embValRing (p := p))}
    {x : Fin r → B} {f : B →ₐ[New.embValRing (p := p)] ℂ}
    {Ψ : AddChar (New.specOver (New.embValRing (p := p)) ℂ ⟶ A) ℂ}
    {T : New.Raynaud.CartierTorsionTower (S := 𝓞 (P.E s)) (New.embValRing (p := p)) A p Ψ}
    {t : T.ring 1 →ₐ[New.embValRing (p := p)] B}
    (hcard : Fintype.card (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal) = p ^ (r : ℕ))
    (hlift : ∀ u, IsLocalRing.residue (New.embValRing (p := p)) (χ_fund u) = cmPrimeResidue p (New.Φ τ) u)
    (hprim : IsPrimitiveRoot (f (t (T.character 1))) p)
    (hradii : ∀ i : Fin r, f (x i) ≠ 0 ∧ -Real.logb p ‖New.ιₚ (f (x i))‖ =
      New.CarryWeight.radius p r (fun n ↦
        ((Finset.univ.filter fun l : InfinitePlace (P.E s) ↦
          ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l) a =
            reducedCMEmbedding p (New.Φ τ) a ^ p ^ (n : Fin r).val).card : ℚ) /
          ((New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.ramificationIdx ℤ : ℚ)) i.val)
    {U : A.left.Opens} {z : ι → Γ(A.left, U)}
    {m : 𝓞 (P.E s) → Matrix ι ι (New.embValRing (p := p))}
    (chart : New.IsLieChart A (𝟙 _) U z m)
    {Y : New.specOver (New.embValRing (p := p))
      (MvPowerSeries ι (New.embValRing (p := p))) ⟶ A}
    (hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {L : (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal) →ₙ*
      (MvPowerSeries ι (New.valRingCp p) →ₐ[New.valRingCp p]
        MvPowerSeries ι (New.valRingCp p))}
    {H : Fin r → MvPowerSeries ι (New.valRingCp p)}
    (family : IsTameKernelLiftFamily (New.Φ τ) χ_fund x j hY L H)
    (hsep : SeparatesPrimeKernelTangents (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal m H)
    {v : InfinitePlace (P.E s) → ι → New.embValRing (p := p)}
    {idx : InfinitePlace (P.E s) → ι}
    (hv1 : ∀ l, v l (idx l) = 1)
    (heig : ∀ l a, m a *ᵥ v l = integralCMEmbedding p (New.Φ l) a • v l)
    (htame : ∀ l, HasMarkedTameLinearPart r (New.Φ τ) (New.Φ l) χ_fund (v l) L)
    (hMeig : HasMarkedEigenbasis (New.Φ τ) χ_fund m L v r)
    {G_ser : MvPowerSeries ι (New.valRingCp p)}
    {e : MvPowerSeries ι (New.valRingCp p) →ₐ[New.valRingCp p]
      New.valRingCp p}
    (hG0 : MvPowerSeries.constantCoeff G_ser = 1)
    (heG : (e G_ser : ℂ_[p]) = New.ιₚ (f (t (T.character 1))))
    {g_alg : B →ₐ[New.embValRing (p := p)] New.valRingCp p}
    (hg_val : ∀ b, (g_alg b : ℂ_[p]) = New.ιₚ (f b))
    (hjoint : New.specOver.map ((e.restrictScalars (New.embValRing (p := p))).comp
        (New.Raynaud.CartierTorsionTower.chartCoefficientMap
          (O := New.embValRing (p := p)) (D := New.valRingCp p))) ≫ Y =
      New.specOver.map g_alg ≫ j)
    (hq_kill : ∀ a ∈ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal, ∀ i,
        ((e.restrictScalars (New.embValRing (p := p))).comp
          (New.Raynaud.CartierTorsionTower.chartCoefficientMap
            (O := New.embValRing (p := p)) (D := New.valRingCp p)))
          (New.Raynaud.parameterValue z (a • Y) i) = 0)
    (hG_p : New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) G_ser = G_ser ^ p)
    (hsum_e : ∀ H' : MvPowerSeries ι (New.valRingCp p),
      HasSum (fun d' : ι →₀ ℕ ↦
        ((MvPowerSeries.coeff d' H' : New.valRingCp p) : ℂ_[p]) *
        d'.prod (fun i n ↦ (e (X i) : ℂ_[p]) ^ n)) (e H' : ℂ_[p]))
    {a_gen π_unif : 𝓞 (P.E s)}
    (ha_ord : orderOf (Ideal.Quotient.mk (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal a_gen) =
      Fintype.card (𝓞 (P.E s) ⧸ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)ˣ)
    (hπ_mem : π_unif ∈ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal)
    (hπ_not_sq : π_unif ∉ (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal ^ 2)
    (hK1_int : ∀ ℓ : ι → New.valRingCp p,
        ∃ (c : Fin r → New.valRingCp p) (t_vec : ι → New.valRingCp p),
          ℓ = (∑ k, c k • fun i ↦ coeff (Finsupp.single i 1) (H k)) +
            t_vec ᵥ* (m π_unif).map (algebraMap (New.embValRing (p := p)) (New.valRingCp p)))
    (l : InfinitePlace (P.E s)) (k : Fin (r : ℕ))
    (hrow : ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l) a =
      reducedCMEmbedding p (New.Φ τ) a ^ p ^ k.val) :
    let w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    let ram := w.asIdeal.ramificationIdx ℤ
    let d_row (n : ℕ) : ℕ :=
      if n < (r : ℕ) then
        (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦
          ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l') a =
            reducedCMEmbedding p (New.Φ τ) a ^ p ^ n).card
      else 0
    ‖∑ i : ι,
        MvPowerSeries.coeff (Finsupp.single i 1)
          (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G_ser) *
          New.ιₚ (v l i : ℂ)‖ =
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
        ((New.CarryWeight.radius p (r : ℕ) (rowCost d_row ram) k.val : ℚ) : ℝ))) := by
  intro w ram d_row
  obtain ⟨W_mat, lab, hVW, hWV, hlab_iff, hm_diag, hL_diag, hπ_norm⟩ := hMeig
  let u_gen : 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal a_gen
  let Sε_D := fun i ↦ L u_gen (X i)
  let Sπ_D := fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) π_unif (X i)
  let Sp_D := fun i ↦ New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) (X i)
  obtain ⟨hSε_D0, hSπ_D0, hSp_D0, hεq_D, hεqm1_D, hπε_D, hpε_D, hpπ_D, hSplin, hζ, hhom,
    hjac_Sπ, hjac_Sπ_D, hjac_Sε⟩ := eq5_series_identities τ hcard hlift chart hY family ha_ord
  let V_mat : Matrix ι (InfinitePlace (P.E s)) ℂ_[p] :=
    fun i l' ↦ New.ιₚ (v l' i : ℂ)
  have hεV : jac (mapFam Sε_D) * V_mat =
      V_mat *
        Matrix.diagonal (Tate.EigenbasisFacts.eig (New.ιₚ (χ_fund u_gen : ℂ))
          (fun k' : Fin (r : ℕ) ↦ p ^ (k' : ℕ)) lab) := by
    have hdiag_eq : (fun l' : InfinitePlace (P.E s) ↦
          (lab l').elim (0 : ℂ_[p]) (fun k' ↦ New.ιₚ (χ_fund u_gen : ℂ) ^ p ^ (k' : ℕ))) =
        Tate.EigenbasisFacts.eig (New.ιₚ (χ_fund u_gen : ℂ))
          (fun k' : Fin (r : ℕ) ↦ p ^ (k' : ℕ)) lab := by
      funext l'
      cases hl' : lab l' with
      | none => simp [Tate.EigenbasisFacts.eig, hl']
      | some k' => simp [Tate.EigenbasisFacts.eig, hl']
    rw [hjac_Sε, ← hdiag_eq]
    exact hL_diag u_gen
  have hπV : jac (mapFam Sπ_D) * V_mat =
      V_mat *
        Matrix.diagonal (fun l' : InfinitePlace (P.E s) ↦ New.ιₚ (New.Φ l' (π_unif : P.E s))) := by
    rw [hjac_Sπ]; exact hm_diag π_unif
  have hcard_row : ∀ k' : Fin (r : ℕ),
      (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦ lab l' = some k').card = d_row k'.val := by
    intro k'
    dsimp only [d_row]
    rw [ite_eq_left k'.isLt]
    congr 1; ext l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hlab_iff l' k'
  have hGp : (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G_ser).subst (mapFam Sp_D) =
      MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G_ser ^ p := by
    rw [← map_subst_mapFam hSp_D0]
    have hsub : G_ser.subst Sp_D = G_ser ^ p :=
      (formalOrderPullback_eq_subst hY (p : 𝓞 (P.E s)) G_ser).symm.trans hG_p
    rw [hsub, map_pow]
  have hξ_lt : ∀ i, ‖(e (X i) : ℂ_[p])‖ < 1 := fun i ↦
    lt_of_le_of_ne (New.mem_valRingCp.1 (e (X i)).2)
      (fun h ↦ New.Raynaud.not_isUnit_eval_X e i (New.isUnit_integer_iff_norm_eq_one.2 h))
  have hξπ : ∀ i, eval (fun z' ↦ (e (X z') : ℂ_[p])) (mapFam Sπ_D i) = 0 := fun i ↦ by
    dsimp only [mapFam]
    rw [eval_map_eq_of_hasSum e hsum_e]
    change (e (New.Raynaud.formalOrderPullback hY (New.valRingCp p) π_unif (X i)) : ℂ_[p]) = 0
    rw [New.Raynaud.formalOrderPullback_X]
    have hkill := hq_kill π_unif hπ_mem i
    change e (MvPowerSeries.map (algebraMap (New.embValRing (p := p)) (New.valRingCp p)) _) = 0 at hkill
    rw [hkill]; rfl
  have hξε : ∀ i, eval (fun z' ↦ (e (X z') : ℂ_[p]))
      (Tate.LimitEndomorphism.iter (mapFam Sε_D) (p ^ (r : ℕ) - 1) i) = (e (X i) : ℂ_[p]) := fun i ↦ by
    have hiter_eq : Tate.LimitEndomorphism.iter (mapFam Sε_D) (p ^ (r : ℕ) - 1) i =
        MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) (L 1 (X i)) := by
      rw [← iter_mapFam hSε_D0, mapFam_apply]
      exact congrArg (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]))
        (congrFun hεqm1_D i)
    rw [hiter_eq, eval_map_eq_of_hasSum e hsum_e]
    exact congrArg (fun x' : New.valRingCp p ↦ (x' : ℂ_[p])) ((family.2.2.2 e g_alg hjoint).2.1 i)
  have hxs : ∀ k' : Fin (r : ℕ), 0 < d_row k'.val →
      ‖eval (fun z' ↦ (e (X z') : ℂ_[p])) (mapFam H k')‖ =
        (p : ℝ) ^ (-((New.CarryWeight.radius p (r : ℕ) (rowCost d_row ram) k'.val : ℚ) : ℝ)) := by
    intro k' _
    dsimp only [mapFam]
    rw [eval_map_eq_of_hasSum e hsum_e, (family.2.2.2 e g_alg hjoint).1 k', hg_val]
    obtain ⟨hfx_ne, hfx_rad⟩ := hradii k'
    have hfx_pos : 0 < ‖New.ιₚ (f (x k'))‖ := norm_pos_iff.2 ((map_ne_zero New.ιₚ).2 hfx_ne)
    have hp1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
    have hrad_eq := carryWeight_radius_rowCost_eq (p := p) (r := r) (ram := ram)
      (fun n ↦ (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦
        ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l') a =
          reducedCMEmbedding p (New.Φ τ) a ^ p ^ n).card) k'
    rw [show d_row = fun n ↦ if n < (r : ℕ) then _ else 0 from rfl, hrad_eq, ← hfx_rad, neg_neg,
      Real.rpow_logb (by positivity) hp1.ne' hfx_pos]
  have hζp_prim : IsPrimitiveRoot (New.ιₚ (f (t (T.character 1)))) p :=
    hprim.map_of_injective New.ιₚ.injective
  have hχξ : eval (fun z' ↦ (e (X z') : ℂ_[p]))
      (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G_ser) =
      New.ιₚ (f (t (T.character 1))) := by
    rw [eval_map_eq_of_hasSum e hsum_e]; exact heG
  have hmain := norm_dlog_character_Cp_of_eigenbasis (p := p) (h := (r : ℕ)) (ram := ram)
    (d_row := d_row) r.pos (w.asIdeal.ramificationIdx_pos ℤ) hSε_D0 hSπ_D0 hSp_D0 hεq_D
    hπε_D hpε_D hpπ_D hSplin hζ family.2.1 hhom (V := V_mat) hVW hWV hεV hπV hcard_row
    (hπ_norm π_unif hπ_mem hπ_not_sq) hjac_Sπ_D hK1_int hG0 hGp hξ_lt hξπ hξε hxs
    (hζp_prim.ne_one hp.out.one_lt) hζp_prim.pow_eq_one hχξ l k ((hlab_iff l k).2 hrow)
  have hunit := family.unit_marked_gradient hsep hcard hlift (New.Φ l) (v l) (hv1 l)
    (heig l) (htame l) k hrow
  have hnorm_unit : ‖∑ i, MvPowerSeries.coeff (Finsupp.single i 1) (mapFam H k) * New.ιₚ (v l i : ℂ)‖ = 1 := by
    have h1 : ‖((∑ i, MvPowerSeries.coeff (Finsupp.single i 1) (H k) *
        algebraMap (New.embValRing (p := p)) (New.valRingCp p) (v l i) : New.valRingCp p) : ℂ_[p])‖ = 1 :=
      New.isUnit_integer_iff_norm_eq_one.1 hunit
    have hsum_eq : (∑ i, MvPowerSeries.coeff (Finsupp.single i 1) (mapFam H k) * New.ιₚ (v l i : ℂ)) =
        (New.valRingCp p).subtype (∑ i, MvPowerSeries.coeff (Finsupp.single i 1) (H k) *
          algebraMap (New.embValRing (p := p)) (New.valRingCp p) (v l i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      simp only [mapFam, coeff_map, New.valRingCp.algebraMap_apply, Subring.coe_subtype,
        coe_algebraMap_embValRing_valRingCp]
    rw [hsum_eq]; exact h1
  rw [hnorm_unit, one_mul] at hmain
  exact hmain

/-- **Core `erh-17` × `erh-13` Join:** any `A` over `embValRing (p := p)` of relative dimension
`|InfinitePlace (P.E s)|` equipped with `erh-17`'s `HasMarkedCartierTowerAt p (Φ τ) A` satisfies
**literal equation (5)** (`HasPhysicalCharacterValuation p τ A`) for EVERY prime `p` (including
`p = 2` and wild ramified primes!) and EVERY CM mark `τ`. -/
theorem hasPhysicalCharacterValuation_of_hasMarkedCartierTowerAt
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (τ : InfinitePlace (P.E s))
    {A : Over (Spec (CommRingCat.of (New.embValRing (p := p))))}
    [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    (hdimA : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) A.hom)
    (htower : HasMarkedCartierTowerAt (P := P) (s := s) p (New.Φ τ) A) :
    HasPhysicalCharacterValuation (P := P) (s := s) p τ A := by
  have : IsAdicComplete (Ideal.span {(p : New.valRingCp p)}) (New.valRingCp p) :=
    valRingCp_isAdicComplete p
  obtain ⟨B, j, grp, act, kernel, columns, r, χ_fund, x, δ, f, Ψ, T, t, hcard, hlift,
    coords, _, _, _, hprim, _, hradii, hocc, _⟩ := htower
  let := grp
  let := act
  obtain ⟨U, z, m, D, chart, ⟨Y, hY, _⟩, basis⟩ := columns
  have heval := hocc ⟨0, τ, fun a ↦ by simp⟩ (Fin (Fintype.card (InfinitePlace (P.E s))))
    U z chart.isEtaleChart Y hY
  obtain ⟨L, H, family, jets⟩ := kernel.exists_tameKernelLiftFamily coords hY hdimA
  have hsep := jets.separates family.2.1 kernel.2.2.2.2.1 chart hY
  have htests := hsep.hasUniformizerTangentTests chart hY family hcard hlift
  choose idx v c hv1 hc_ne hD_read heig _ using basis
  have htame (l : InfinitePlace (P.E s)) :=
    markedTameLinearPart chart hY L family.1 hcard hlift (New.Φ l) (v l) (heig l)
  have hMeig := hasMarkedEigenbasis hcard hlift D v c hc_ne hD_read heig htame
  obtain ⟨G_ser, e, hG0, hG_rep, heG, ⟨g_alg, hg_val, hjoint⟩, hq_kill, _, _, hG_p, hsum_e⟩ := heval
  obtain ⟨a_gen, ha_ord, hπ_mem, hπ_not_sq, _, _, ⟨_, _, _, hK1_int⟩, _⟩ := htests
  have hr_eq : (r : ℕ) = (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.inertiaDeg ℤ := by
    let w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
    have hq := w.q_eq_pow_inertiaDeg (New.natCast_mem_placeOfEmb (σ := New.ιₚ.comp (New.Φ τ)))
    have hnorm : w.q = Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) := by
      rw [New.FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    exact Nat.pow_right_injective hp.out.one_lt (hcard.symm.trans (hnorm.symm.trans hq))
  have h_eq5 : ∀ (l : InfinitePlace (P.E s)) (k : ℕ),
      k < (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.inertiaDeg ℤ →
      (∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l) a =
        reducedCMEmbedding p (New.Φ τ) a ^ p ^ k) →
      ‖∑ i, MvPowerSeries.coeff (Finsupp.single i 1)
          (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G_ser) *
          New.ιₚ (v l i : ℂ)‖ =
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p
            ((New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.inertiaDeg ℤ)
            (rowCost (fun n ↦
              if n < (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.inertiaDeg ℤ then
                (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦
                  ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l') a =
                    reducedCMEmbedding p (New.Φ τ) a ^ p ^ n).card
              else 0)
              ((New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.ramificationIdx ℤ)) k : ℚ) : ℝ))) := by
    intro l k hk hrow
    have hres := eq5_of_unpacked_chart τ hcard hlift hprim hradii chart hY family hsep
      hv1 heig htame hMeig hG0 heG hg_val hjoint hq_kill (hG_p hY) hsum_e ha_ord
      hπ_mem hπ_not_sq hK1_int l ⟨k, hr_eq.symm ▸ hk⟩ hrow
    simpa only [hr_eq] using hres
  exact ⟨U, z, m, D, Y, Ψ, T, G_ser, v, chart, ⟨hY, hG0, hG_rep, hG_p hY⟩,
    fun l ↦ ⟨idx l, c l, hv1 l, hc_ne l, hD_read l⟩, h_eq5,
    h_eq5 τ 0 (hr_eq ▸ r.pos) (fun a ↦ by simp)⟩

/-- **Physical Equation (5) on ANY CM `CubicalFibreModel` (`h1-full-proof-audit.md` §3):**
instantiates `hasPhysicalCharacterValuation_of_hasMarkedCartierTowerAt` directly on the
base-changed integral CM abelian scheme `(Over.pullback (integralBase σ p)).obj M.group`
for **EVERY** prime `p` (including `p = 2` and wild ramified primes!) and **EVERY** CM mark `τ`. -/
theorem exists_physicalCharacterValuation_at_mark
    {K : Type} [Field K] {σ : K →+* ℂ}
    {M : ERH.VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [ModuleObj (𝓞 (P.E s)) M.group]
    (u : New.Uniformisation ((Over.pullback (complexBase σ)).obj M.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (mark : ∀ (a : 𝓞 (P.E s)) (γ : Unit → P.E s),
      u.expMap (New.realImage (a.val • γ)) = a • u.expMap (New.realImage γ))
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) M.group.hom)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (τ : InfinitePlace (P.E s)) :
    HasPhysicalCharacterValuation (P := P) (s := s) p τ
      ((Over.pullback (integralBase σ p)).obj M.group) :=
  hasPhysicalCharacterValuation_of_hasMarkedCartierTowerAt τ
    ((smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (.of_hasPullback M.group.hom (integralBase σ p)) dim)
    (exists_markedPrimeKernel_cartier_tower (M := M) u mark dim p (New.Φ τ))

/-! ## §3. All-Orbit Multi-Prime Physical Character Series on Any Fixed Lie Chart -/

/-- Any two distinct infinite places of `P.E s` have distinct restrictions of `New.Φ` to
`𝓞 (P.E s)`. -/
private lemma exists_ringOfIntegers_phi_ne {l₁ l₂ : InfinitePlace (P.E s)} (hne : l₁ ≠ l₂) :
    ∃ a : 𝓞 (P.E s), New.Φ l₁ (a : P.E s) ≠ New.Φ l₂ (a : P.E s) := by
  by_contra h
  push Not at h
  have hΦ : New.Φ l₁ = New.Φ l₂ :=
    IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 (P.E s))) (RingHom.ext fun a ↦ h a)
  exact hne (by rw [← New.mk_Φ l₁, ← New.mk_Φ l₂, hΦ])

/-- Nonzero eigenvectors of a commuting family `m : 𝓞 (P.E s) → Matrix ι ι (embValRing p)` for the
pairwise distinct CM embeddings `New.Φ l` are linearly independent over `ℂ`, and when
`Fintype.card ι = Fintype.card (InfinitePlace (P.E s))` they form a `ℂ`-linear equivalence
`(InfinitePlace (P.E s) × Unit → ℂ) ≃ₗ[ℂ] (ι → ℂ)`. -/
private lemma exists_linearEquiv_of_primitiveEigenvectors
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard_ι : Fintype.card ι = Fintype.card (InfinitePlace (P.E s)))
    {m : 𝓞 (P.E s) → Matrix ι ι (New.embValRing (p := p))}
    {v : InfinitePlace (P.E s) → ι → New.embValRing (p := p)}
    {idx : InfinitePlace (P.E s) → ι}
    (hv1 : ∀ l, v l (idx l) = 1)
    (heig : ∀ l a, m a *ᵥ v l = integralCMEmbedding p (New.Φ l) a • v l) :
    ∃ D : (InfinitePlace (P.E s) × Unit → ℂ) ≃ₗ[ℂ] (ι → ℂ),
      ∀ l : InfinitePlace (P.E s),
        D (Pi.single (l, ()) (1 : ℂ)) = (algebraMap (New.embValRing (p := p)) ℂ) ∘ v l := by
  let col (l : InfinitePlace (P.E s)) : ι → ℂ := fun i ↦ (v l i : ℂ)
  have hcol_eig (l : InfinitePlace (P.E s)) (a : 𝓞 (P.E s)) :
      ((m a).map (algebraMap (New.embValRing (p := p)) ℂ)) *ᵥ col l =
        New.Φ l (a : P.E s) • col l := by
    ext i
    have h1 := congrArg (fun x : New.embValRing (p := p) ↦ (x : ℂ)) (congrFun (heig l a) i)
    have hcoe : (integralCMEmbedding p (New.Φ l) a : ℂ) = New.Φ l (a : P.E s) := rfl
    simpa [col, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hcoe] using h1
  have hlin_ind : ∀ (S : Finset (InfinitePlace (P.E s))) (c : InfinitePlace (P.E s) → ℂ),
      (∑ l ∈ S, c l • col l) = 0 → ∀ l ∈ S, c l = 0 := by
    intro S
    induction hN : S.card using Nat.strong_induction_on generalizing S with
    | _ N ih =>
      intro c hsum l hl
      by_cases hsub : S = {l}
      · subst hsub
        rw [Finset.sum_singleton] at hsum
        have hi := congrFun hsum (idx l)
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col, hv1 l, OneMemClass.coe_one,
          mul_one] at hi
        exact hi
      · have hex : ∃ l₀ ∈ S, l₀ ≠ l := by
          by_contra hno
          push Not at hno
          exact hsub (Finset.eq_singleton_iff_unique_mem.2 ⟨hl, fun x hx ↦ hno x hx⟩)
        obtain ⟨l₀, hl₀, hl₀_ne⟩ := hex
        obtain ⟨a, ha_ne⟩ := exists_ringOfIntegers_phi_ne hl₀_ne
        let M : Matrix ι ι ℂ := (m a).map (algebraMap (New.embValRing (p := p)) ℂ)
        have hM_sum : ∑ x ∈ S, (c x * (New.Φ x (a : P.E s) - New.Φ l₀ (a : P.E s))) • col x = 0 := by
          have h1 : M *ᵥ (∑ x ∈ S, c x • col x) = 0 := by rw [hsum, Matrix.mulVec_zero]
          have h2 : New.Φ l₀ (a : P.E s) • (∑ x ∈ S, c x • col x) = 0 := by rw [hsum, smul_zero]
          have h3 : M *ᵥ (∑ x ∈ S, c x • col x) - New.Φ l₀ (a : P.E s) • (∑ x ∈ S, c x • col x) = 0 := by
            rw [h1, h2, sub_self]
          rw [← h3, Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Matrix.mulVec_smul, hcol_eig x a, smul_smul, smul_smul, ← sub_smul]
          congr 1; ring
        have h_erase : ∑ x ∈ S.erase l₀,
            (c x * (New.Φ x (a : P.E s) - New.Φ l₀ (a : P.E s))) • col x = 0 := by
          rw [← Finset.add_sum_erase S _ hl₀] at hM_sum
          simpa only [sub_self, mul_zero, zero_smul, zero_add] using hM_sum
        have hlt : (S.erase l₀).card < N := by
          rw [← hN]; exact Finset.card_erase_lt_of_mem hl₀
        have hl_er : l ∈ S.erase l₀ := Finset.mem_erase.2 ⟨hl₀_ne.symm, hl⟩
        have hzero := ih (S.erase l₀).card hlt (S.erase l₀) rfl
          (fun x ↦ c x * (New.Φ x (a : P.E s) - New.Φ l₀ (a : P.E s))) h_erase l hl_er
        exact (mul_eq_zero.1 hzero).resolve_right (sub_ne_zero.2 ha_ne.symm)
  let f : (InfinitePlace (P.E s) × Unit → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun x i ↦ ∑ l : InfinitePlace (P.E s), x (l, ()) * col l i
      map_add' := fun x y ↦ funext fun i ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum : (∑ l ∈ Finset.univ, x (l, ()) • col l) = 0 := by
      ext i
      have hfi : ∑ l : InfinitePlace (P.E s), x (l, ()) * col l i = 0 := congrFun hx i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hfi
    ext ⟨l, u⟩
    cases u
    exact hlin_ind Finset.univ (fun l' ↦ x (l', ())) hsum l (Finset.mem_univ l)
  have hfinrank : Module.finrank ℂ (InfinitePlace (P.E s) × Unit → ℂ) = Module.finrank ℂ (ι → ℂ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_prod, Fintype.card_unique (α := Unit),
      mul_one, hcard_ι]
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).1 hf_inj⟩
  refine ⟨LinearEquiv.ofBijective f hf_bij, fun l ↦ funext fun i ↦ ?_⟩
  change ∑ l' : InfinitePlace (P.E s),
    (Pi.single (l, ()) (1 : ℂ) : InfinitePlace (P.E s) × Unit → ℂ) (l', ()) * col l' i = (v l i : ℂ)
  rw [Finset.sum_eq_single l]
  · simp [col]
  · intro l' _ hne
    rw [Pi.single_eq_of_ne (fun h ↦ hne (congrArg Prod.fst h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ l) h

/-- Chain rule for `markedDifferential` under substitution by a zero-constant-term family `S`:
`markedDifferential f v (G.subst S) = markedDifferential f (J.map f *ᵥ v) G`, where `J i j` is the
linear coefficient of `S i` in variable `j`. -/
private lemma markedDifferential_subst_of_constantCoeff_zero
    {R F ι : Type} [CommRing R] [CommRing F] [Fintype ι] [DecidableEq ι]
    (f : R →+* F) (v : ι → F) (G : MvPowerSeries ι R) (S : ι → MvPowerSeries ι R)
    (hS0 : ∀ i, constantCoeff (S i) = 0) :
    let J : Matrix ι ι R := fun i j ↦ coeff (Finsupp.single j 1) (S i)
    markedDifferential f v (G.subst S) = markedDifferential f (J.map f *ᵥ v) G := by
  intro J
  have hcoeff (j : ι) :
      coeff (Finsupp.single j 1) (G.subst S) = ∑ i : ι, coeff (Finsupp.single i 1) G * J i j := by
    have hpow0 : ∀ (i : ι) (n : ℕ) (γ : ι →₀ ℕ), γ.degree < n → coeff γ (S i ^ n) = 0 := by
      intro i n
      induction n with
      | zero => intro γ hγ; omega
      | succ n ih =>
        intro γ hγ
        rw [pow_succ, coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum : x.1.degree + x.2.degree = γ.degree := by
          rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
        by_cases hx2 : x.2 = 0
        · rw [hx2, coeff_zero_eq_constantCoeff, hS0 i, mul_zero]
        · have hx2_pos : 0 < x.2.degree := Nat.pos_of_ne_zero fun h0 ↦
            hx2 ((Finsupp.degree_eq_zero_iff x.2).1 h0)
          rw [ih x.1 (by omega), zero_mul]
    have hprod0 : ∀ (β : ι →₀ ℕ) (γ : ι →₀ ℕ), γ.degree < β.degree →
        coeff γ (β.prod fun i e ↦ S i ^ e) = 0 := by
      intro β
      induction β using Finsupp.induction with
      | zero => intro γ hγ; simp at hγ
      | single_add s' e b' hs' he ihb =>
        intro γ hγ
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun i e' ↦ S i ^ e') (pow_zero _), coeff_mul]
        have hdeg_add : (Finsupp.single s' e + b').degree = e + b'.degree := by
          rw [map_add, Finsupp.degree_single]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum : x.1.degree + x.2.degree = γ.degree := by
          rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
        by_cases hx1 : x.1.degree < e
        · rw [hpow0 s' e x.1 hx1, zero_mul]
        · rw [ihb x.2 (by omega), mul_zero]
    rw [coeff_subst (hasSubst_of_constantCoeff_zero hS0),
      finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun i : ι ↦ Finsupp.single i 1)]
    · rw [Finset.sum_image (fun a _ b _ h ↦ Finsupp.single_left_injective one_ne_zero h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.prod_single_index (h := fun s' e ↦ S s' ^ e) (pow_zero _), pow_one, smul_eq_mul]
    · intro β hβ
      rw [Function.mem_support] at hβ
      by_cases hβ0 : β = 0
      · exfalso; subst hβ0
        rw [Finsupp.prod_zero_index, coeff_one,
          ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), smul_zero] at hβ
        exact hβ rfl
      · by_cases hgt : 1 < β.degree
        · exfalso
          exact hβ (by rw [hprod0 β (Finsupp.single j 1) (by simpa using hgt), smul_zero])
        · have hdeg1 : β.degree = 1 := by
            have hpos : 0 < β.degree := Nat.pos_of_ne_zero fun h0 ↦
              hβ0 ((Finsupp.degree_eq_zero_iff β).1 h0)
            omega
          obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff β).mp (show β.sum (fun _ n ↦ n) = 1 from hdeg1)
          exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
  unfold markedDifferential
  simp_rw [hcoeff, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, mul_assoc]

/-- **All-Orbit Physical Character Theorem on ANY Fixed Lie Chart (ALL primes `p`, incl. `p = 2`
and wild ramified primes!):**
On an integral CM abelian scheme `A` over `embValRing (p := p)` of relative dimension
`|InfinitePlace (P.E s)|` equipped with `HasMarkedCartierTowerAt p (Φ τ) A` at every CM mark `τ`,
for **ANY** fixed Lie chart `(U, z, m, chart, Y, hY)` indexed by `ι` (`|ι| = |P.Φ s|`) with
primitive integral `m`-eigenvectors `v`, there exists **ONE SINGLE** integral formal character
`G : MvPowerSeries ι (valRingCp p)` (`constantCoeff G = 1`, `formalOrderPullback hY p G = G ^ p`)
simultaneously realizing **literal equation (5)** at **EVERY** CM mark `l : InfinitePlace (P.E s)`
across ALL primes `w ∣ p` of `P.E s`! -/
theorem exists_allOrbit_physicalCharacter_on_lieChart
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard_ι : Fintype.card ι = Fintype.card (InfinitePlace (P.E s)))
    {A : Over (Spec (CommRingCat.of (New.embValRing (p := p))))}
    [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    (hdimA : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) A.hom)
    (htowers : ∀ τ : InfinitePlace (P.E s), HasMarkedCartierTowerAt (P := P) (s := s) p (New.Φ τ) A)
    {U : A.left.Opens} {z : ι → Γ(A.left, U)}
    {m : 𝓞 (P.E s) → Matrix ι ι (New.embValRing (p := p))}
    (chart : New.IsLieChart A (𝟙 _) U z m)
    {Y : New.specOver (New.embValRing (p := p))
      (MvPowerSeries ι (New.embValRing (p := p))) ⟶ A}
    (hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {v : InfinitePlace (P.E s) → ι → New.embValRing (p := p)}
    {idx : InfinitePlace (P.E s) → ι}
    (hv1 : ∀ l, v l (idx l) = 1)
    (heig : ∀ l a, m a *ᵥ v l = integralCMEmbedding p (New.Φ l) a • v l) :
    letI := geometricChartAlgebra p
    ∃ G : MvPowerSeries ι (New.valRingCp p),
      MvPowerSeries.constantCoeff G = 1 ∧
      New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) G = G ^ p ∧
      ∀ l : InfinitePlace (P.E s),
        let w := New.placeOfEmb (New.ιₚ.comp (New.Φ l))
        let r : ℕ := w.asIdeal.inertiaDeg ℤ
        let ram : ℕ := w.asIdeal.ramificationIdx ℤ
        let d_row (n : ℕ) : ℕ :=
          if n < r then
            (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦
              ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l') a =
                reducedCMEmbedding p (New.Φ l) a ^ p ^ n).card
          else 0
        ‖∑ i : ι, MvPowerSeries.coeff (Finsupp.single i 1)
            (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G) *
            New.ιₚ (v l i : ℂ)‖ =
          (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
            ((New.CarryWeight.radius p r (rowCost d_row ram) 0 : ℚ) : ℝ))) := by
  let := geometricChartAlgebra p
  have : IsAdicComplete (Ideal.span {(p : New.valRingCp p)}) (New.valRingCp p) :=
    valRingCp_isAdicComplete p
  obtain ⟨D, hD_read⟩ := exists_linearEquiv_of_primitiveEigenvectors hcard_ι hv1 heig
  have hdim_ι : SmoothOfRelativeDimension (Fintype.card ι) A.hom := hcard_ι.symm ▸ hdimA
  -- Step 1: For each CM mark `τ`, construct a tame-projected character `Q τ = L 1 G_τ` on `(U, z, Y, hY)`
  -- supported strictly on `w = placeOfEmb (ιₚ ∘ Φ τ)` and satisfying eq. (5) at every `l` above `w`.
  have h_local (τ : InfinitePlace (P.E s)) :
      ∃ Q : MvPowerSeries ι (New.valRingCp p),
        MvPowerSeries.constantCoeff Q = 1 ∧
        New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) Q = Q ^ p ∧
        (∀ l : InfinitePlace (P.E s),
          New.placeOfEmb (New.ιₚ.comp (New.Φ l)) ≠ New.placeOfEmb (New.ιₚ.comp (New.Φ τ)) →
          markedDifferential (algebraMap (New.valRingCp p) ℂ_[p])
            (fun i ↦ New.ιₚ (v l i : ℂ)) Q = 0) ∧
        (∀ l : InfinitePlace (P.E s),
          New.placeOfEmb (New.ιₚ.comp (New.Φ l)) = New.placeOfEmb (New.ιₚ.comp (New.Φ τ)) →
          let w := New.placeOfEmb (New.ιₚ.comp (New.Φ l))
          let r : ℕ := w.asIdeal.inertiaDeg ℤ
          let ram : ℕ := w.asIdeal.ramificationIdx ℤ
          let d_row (n : ℕ) : ℕ :=
            if n < r then
              (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦
                ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l') a =
                  reducedCMEmbedding p (New.Φ l) a ^ p ^ n).card
            else 0
          ‖markedDifferential (algebraMap (New.valRingCp p) ℂ_[p])
              (fun i ↦ New.ιₚ (v l i : ℂ)) Q‖ =
            (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
              ((New.CarryWeight.radius p r (rowCost d_row ram) 0 : ℚ) : ℝ)))) := by
    obtain ⟨B, j, grp, act, kernel, _, r, χ_fund, x, δ, f, Ψ, T, t, hcard, hlift,
      coords, _, _, _, hprim, _, hradii, hocc, _⟩ := htowers τ
    let := grp
    let := act
    have heval := hocc ⟨0, τ, fun a ↦ by simp⟩ ι U z chart.isEtaleChart Y hY
    obtain ⟨L, H, family, jets⟩ := kernel.exists_tameKernelLiftFamily coords hY hdim_ι
    have hsep := jets.separates family.2.1 kernel.2.2.2.2.1 chart hY
    have htests := hsep.hasUniformizerTangentTests chart hY family hcard hlift
    have htame (l : InfinitePlace (P.E s)) :=
      markedTameLinearPart chart hY L family.1 hcard hlift (New.Φ l) (v l) (heig l)
    have hMeig := hasMarkedEigenbasis hcard hlift D v (fun _ ↦ 1) (fun _ ↦ one_ne_zero) hD_read heig htame
    obtain ⟨G_ser, e, hG0, _, heG, ⟨g_alg, hg_val, hjoint⟩, hq_kill, _, _, hG_p, hsum_e⟩ := heval
    obtain ⟨a_gen, ha_ord, hπ_mem, hπ_not_sq, _, _, ⟨_, _, _, hK1_int⟩, _⟩ := htests
    let Q : MvPowerSeries ι (New.valRingCp p) := L 1 G_ser
    have hL1_subst : ∀ F, L 1 F = F.subst (fun i ↦ L 1 (X i)) :=
      fun F ↦ family.1.substitution (hY := hY) (p := p) (w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))) 1 F
    have hL1_zero : ∀ i, constantCoeff (L 1 (X i)) = 0 :=
      fun i ↦ family.1.center (hY := hY) (p := p) (w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))) 1 i
    have hQ0 : constantCoeff Q = 1 := by
      dsimp only [Q]
      rw [hL1_subst, constantCoeff_subst (hasSubst_of_constantCoeff_zero hL1_zero),
        finsum_eq_single _ (0 : ι →₀ ℕ)]
      · simp [hG0]
      · intro d hd
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hd
        have h0 : constantCoeff (d.prod fun j' e' ↦ L 1 (X j') ^ e') = 0 := by
          rw [Finsupp.prod, map_prod]
          exact Finset.prod_eq_zero hi (by rw [map_pow, hL1_zero i, zero_pow (Finsupp.mem_support_iff.1 hi)])
        rw [h0, smul_zero]
    have hQp : New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) Q = Q ^ p := by
      dsimp only [Q]
      have hcomm := AlgHom.congr_fun (family.1.1 1 (p : 𝓞 (P.E s))).eq G_ser
      simpa only [AlgHom.mul_apply, hG_p hY, map_pow] using hcomm.symm
    have hdiff_Q (l : InfinitePlace (P.E s)) :
        let J : Matrix ι ι (New.valRingCp p) := fun i j' ↦ coeff (Finsupp.single j' 1) (L 1 (X i))
        markedDifferential (algebraMap (New.valRingCp p) ℂ_[p]) (fun i ↦ New.ιₚ (v l i : ℂ)) Q =
          markedDifferential (algebraMap (New.valRingCp p) ℂ_[p])
            (J.map (algebraMap (New.valRingCp p) ℂ_[p]) *ᵥ fun i ↦ New.ιₚ (v l i : ℂ)) G_ser := by
      dsimp only [Q]
      rw [hL1_subst G_ser]
      exact markedDifferential_subst_of_constantCoeff_zero _ _ G_ser (fun i ↦ L 1 (X i)) hL1_zero
    have hr_eq : (r : ℕ) = (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.inertiaDeg ℤ := by
      let w := New.placeOfEmb (New.ιₚ.comp (New.Φ τ))
      have hq := w.q_eq_pow_inertiaDeg (New.natCast_mem_placeOfEmb (σ := New.ιₚ.comp (New.Φ τ)))
      have hnorm : w.q = Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) := by
        rw [New.FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      exact Nat.pow_right_injective hp.out.one_lt (hcard.symm.trans (hnorm.symm.trans hq))
    refine ⟨Q, hQ0, hQp, fun l hne ↦ ?_, fun l hsame ↦ ?_⟩
    · rw [hdiff_Q l]
      have hJv : (Matrix.of (fun i j' ↦ coeff (Finsupp.single j' 1) (L 1 (X i)))).map
            (algebraMap (New.valRingCp p) ℂ_[p]) *ᵥ (fun i ↦ New.ιₚ (v l i : ℂ)) = 0 := by
        have h0 := ((htame l).2 1).1 hne
        ext i
        have hi := congrArg (algebraMap (New.valRingCp p) ℂ_[p]) (congrFun h0 i)
        simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_sum,
          map_mul, map_zero, Function.comp_apply, New.valRingCp.algebraMap_apply,
          coe_algebraMap_embValRing_valRingCp, Pi.zero_apply] using hi
      change markedDifferential (algebraMap (New.valRingCp p) ℂ_[p])
        ((Matrix.of (fun i j' ↦ coeff (Finsupp.single j' 1) (L 1 (X i)))).map
          (algebraMap (New.valRingCp p) ℂ_[p]) *ᵥ fun i ↦ New.ιₚ (v l i : ℂ)) G_ser = 0
      rw [hJv]
      simp [markedDifferential]
    · obtain ⟨k, hrow⟩ := (htame l).1 hsame
      have hJv : (Matrix.of (fun i j' ↦ coeff (Finsupp.single j' 1) (L 1 (X i)))).map
            (algebraMap (New.valRingCp p) ℂ_[p]) *ᵥ (fun i ↦ New.ιₚ (v l i : ℂ)) =
          fun i ↦ New.ιₚ (v l i : ℂ) := by
        have h1 := ((htame l).2 1).2 k.val hrow
        have hχ1 : χ_fund 1 ^ p ^ k.val = 1 := by rw [MulChar.map_one, one_pow]
        rw [hχ1, map_one (algebraMap (New.embValRing (p := p)) (New.valRingCp p)), one_smul] at h1
        ext i
        have hi := congrArg (algebraMap (New.valRingCp p) ℂ_[p]) (congrFun h1 i)
        simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_sum,
          map_mul, Function.comp_apply, New.valRingCp.algebraMap_apply,
          coe_algebraMap_embValRing_valRingCp] using hi
      have hmd_eq :
          markedDifferential (algebraMap (New.valRingCp p) ℂ_[p]) (fun i ↦ New.ιₚ (v l i : ℂ)) Q =
            ∑ i : ι, MvPowerSeries.coeff (Finsupp.single i 1)
              (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G_ser) *
              New.ιₚ (v l i : ℂ) := by
        rw [hdiff_Q l]
        change markedDifferential (algebraMap (New.valRingCp p) ℂ_[p])
          ((Matrix.of (fun i j' ↦ coeff (Finsupp.single j' 1) (L 1 (X i)))).map
            (algebraMap (New.valRingCp p) ℂ_[p]) *ᵥ fun i ↦ New.ιₚ (v l i : ℂ)) G_ser = _
        rw [hJv]
        unfold markedDifferential
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coeff_map]
      rw [hmd_eq]
      have hres := eq5_of_unpacked_chart τ hcard hlift hprim hradii chart hY family hsep
        hv1 heig htame hMeig hG0 heG hg_val hjoint hq_kill (hG_p hY) hsum_e ha_ord
        hπ_mem hπ_not_sq hK1_int l k hrow
      have hrad_rot :
          markedRowRadius p τ r k.val = markedRowRadius p l r 0 :=
        markedRowRadius_eq_at_mark k hcard hsame hrow
      have hr_l : (r : ℕ) = (New.placeOfEmb (New.ιₚ.comp (New.Φ l))).asIdeal.inertiaDeg ℤ := by
        rw [hsame]; exact hr_eq
      rw [hres]
      congr 2
      congr 1
      have h_lhs := carryWeight_radius_rowCost_eq (p := p) (r := r)
        (ram := (New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.ramificationIdx ℤ)
        (fun n ↦ (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦
          ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l') a =
            reducedCMEmbedding p (New.Φ τ) a ^ p ^ n).card) k
      have h_rhs := carryWeight_radius_rowCost_eq (p := p) (r := r)
        (ram := (New.placeOfEmb (New.ιₚ.comp (New.Φ l))).asIdeal.ramificationIdx ℤ)
        (fun n ↦ (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦
          ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l') a =
            reducedCMEmbedding p (New.Φ l) a ^ p ^ n).card) ⟨0, r.pos⟩
      have hq_eq :
          New.CarryWeight.radius p (r : ℕ)
            (rowCost (fun n ↦ if n < (r : ℕ) then
              (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦
                ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l') a =
                  reducedCMEmbedding p (New.Φ τ) a ^ p ^ n).card
            else 0) ((New.placeOfEmb (New.ιₚ.comp (New.Φ τ))).asIdeal.ramificationIdx ℤ)) k.val =
          New.CarryWeight.radius p (r : ℕ)
            (rowCost (fun n ↦ if n < (r : ℕ) then
              (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦
                ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l') a =
                  reducedCMEmbedding p (New.Φ l) a ^ p ^ n).card
            else 0) ((New.placeOfEmb (New.ιₚ.comp (New.Φ l))).asIdeal.ramificationIdx ℤ)) 0 := by
        rw [h_lhs, h_rhs]
        exact hrad_rot
      simpa only [← hr_l] using congrArg (Rat.cast (K := ℝ)) hq_eq
  -- Step 2: Multiply one `Q τ` per prime `w ∣ p` using `MarkedCharacterProduct.exists_product_at_places`.
  choose Q hQ0 hQp hQ_away hQ_same using h_local
  obtain ⟨G, hG0, hGp, hG_diff⟩ :=
    exists_product_at_places
      (fun l : InfinitePlace (P.E s) ↦ New.placeOfEmb (New.ιₚ.comp (New.Φ l)))
      Q (New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s))) p
      (algebraMap (New.valRingCp p) ℂ_[p]) (fun l i ↦ New.ιₚ (v l i : ℂ))
      hQ0 hQp hQ_away
  refine ⟨G, hG0, hGp, fun l ↦ ?_⟩
  obtain ⟨τ, hsame, hdiff⟩ := hG_diff l
  have hsum_eq :
      (∑ i : ι, MvPowerSeries.coeff (Finsupp.single i 1)
          (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G) *
          New.ιₚ (v l i : ℂ)) =
        markedDifferential (algebraMap (New.valRingCp p) ℂ_[p])
          (fun i ↦ New.ιₚ (v l i : ℂ)) G := by
    unfold markedDifferential
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_map]
  rw [hsum_eq, hdiff]
  exact hQ_same τ l hsame

/-- **All-Orbit Physical Character Theorem on ANY CM `CubicalFibreModel` (ALL primes `p`, incl.
`p = 2` and wild ramified primes!):**
unconditionally instantiates `exists_allOrbit_physicalCharacter_on_lieChart` on
`(Over.pullback (integralBase σ p)).obj M.group` via `exists_markedPrimeKernel_cartier_tower`! -/
theorem exists_allOrbit_physicalCharacter_on_cubicalFibreModel
    {K : Type} [Field K] {σ : K →+* ℂ}
    {M : ERH.VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [ModuleObj (𝓞 (P.E s)) M.group]
    (u : New.Uniformisation ((Over.pullback (complexBase σ)).obj M.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (mark : ∀ (a : 𝓞 (P.E s)) (γ : Unit → P.E s),
      u.expMap (New.realImage (a.val • γ)) = a • u.expMap (New.realImage γ))
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) M.group.hom)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard_ι : Fintype.card ι = Fintype.card (InfinitePlace (P.E s)))
    {U : ((Over.pullback (integralBase σ p)).obj M.group).left.Opens}
    {z : ι → Γ(((Over.pullback (integralBase σ p)).obj M.group).left, U)}
    {m : 𝓞 (P.E s) → Matrix ι ι (New.embValRing (p := p))}
    (chart : New.IsLieChart ((Over.pullback (integralBase σ p)).obj M.group) (𝟙 _) U z m)
    {Y : New.specOver (New.embValRing (p := p))
      (MvPowerSeries ι (New.embValRing (p := p))) ⟶
        (Over.pullback (integralBase σ p)).obj M.group}
    (hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {v : InfinitePlace (P.E s) → ι → New.embValRing (p := p)}
    {idx : InfinitePlace (P.E s) → ι}
    (hv1 : ∀ l, v l (idx l) = 1)
    (heig : ∀ l a, m a *ᵥ v l = integralCMEmbedding p (New.Φ l) a • v l) :
    letI := geometricChartAlgebra p
    ∃ G : MvPowerSeries ι (New.valRingCp p),
      MvPowerSeries.constantCoeff G = 1 ∧
      New.Raynaud.formalOrderPullback hY (New.valRingCp p) (p : 𝓞 (P.E s)) G = G ^ p ∧
      ∀ l : InfinitePlace (P.E s),
        let w := New.placeOfEmb (New.ιₚ.comp (New.Φ l))
        let r : ℕ := w.asIdeal.inertiaDeg ℤ
        let ram : ℕ := w.asIdeal.ramificationIdx ℤ
        let d_row (n : ℕ) : ℕ :=
          if n < r then
            (Finset.univ.filter fun l' : InfinitePlace (P.E s) ↦
              ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (New.Φ l') a =
                reducedCMEmbedding p (New.Φ l) a ^ p ^ n).card
          else 0
        ‖∑ i : ι, MvPowerSeries.coeff (Finsupp.single i 1)
            (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) G) *
            New.ιₚ (v l i : ℂ)‖ =
          (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
            ((New.CarryWeight.radius p r (rowCost d_row ram) 0 : ℚ) : ℝ))) :=
  exists_allOrbit_physicalCharacter_on_lieChart hcard_ι
    ((smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (.of_hasPullback M.group.hom (integralBase σ p)) dim)
    (fun τ ↦ exists_markedPrimeKernel_cartier_tower (M := M) u mark dim p (New.Φ τ))
    chart hY hv1 heig

end PhysicalEq5

end ERH.GeometricSuppliers

end
