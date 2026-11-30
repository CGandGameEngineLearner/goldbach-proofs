import New.Congruences.BrumerStark.RibetFamilyBasis

/-! # The ordinary ratios of the chosen global family

The separating element and global basis give both the diagonal trace comparison
and the ratios in (115)–(116) of Dasgupta–Kakde. The local hypothesis is the first
column of the original ordinary representation in its local basis. -/

namespace ERH.DKRibet

open Matrix Submodule

variable {G f v K T W Q : Type*} [Group G] [Field K] [CommRing T] [HenselianLocalRing T]
  [CommRing W] [Nontrivial W] [Group Q] [Finite Q] [Finite f] [Finite v]

/-- A column of an invertible two-dimensional matrix spans a nonzero proper line. -/
theorem ordinary_column_proper (M : GL (Fin 2) K) :
    K ∙ M.val.col 0 ≠ ⊥ ∧ K ∙ M.val.col 0 ≠ ⊤ := by
  have dim : Module.finrank K (K ∙ M.val.col 0) = 1 :=
    finrank_span_singleton ((Matrix.linearIndependent_cols_of_isUnit M.isUnit).ne_zero 0)
  constructor <;> intro h <;> rw [h] at dim <;> simp at dim

/-- Apply the usual CM/non-CM classification to the local columns when that
classification is already available. -/
theorem ordinary_columns_separated
    (π : G →* Q) (hπ : Function.Surjective π) (q : Q)
    (ρ : f → G →* GL (Fin 2) K) (M : v → f → GL (Fin 2) K)
    (cm : Set f)
    (hcm : ∀ i ∈ cm, ∀ j g, π g = q →
      g ∉ ordinaryLineStabilizer (ρ i) (K ∙ (M j i).val.col 0))
    (hirr : ∀ i ∉ cm, ∀ J : Subgroup G, J.FiniteIndex → ∀ L : Submodule K (Fin 2 → K),
      (∀ g ∈ J, ∀ x ∈ L, (ρ i g).val *ᵥ x ∈ L) → L = ⊥ ∨ L = ⊤) :
    ∃ τ : G, π τ = q ∧ ∀ j i, τ ∉ ordinaryLineStabilizer (ρ i) (K ∙ (M j i).val.col 0) := by
  let L (ji : v × f) := K ∙ (M ji.1 ji.2).val.col 0
  obtain ⟨τ, hτ, hmove⟩ := exists_separating_ordinary_element π hπ q
    (fun ji : v × f ↦ ρ ji.2) L (fun ji ↦ (ordinary_column_proper _).1)
    (fun ji ↦ (ordinary_column_proper _).2) (Prod.snd ⁻¹' cm)
    (fun ji h g hg ↦ hcm _ h _ g hg) (fun ji h J hJ ↦ hirr _ h J hJ _)
  exact ⟨τ,hτ,fun j i ↦ hmove (j,i)⟩

omit [Finite Q] [Finite f] [Finite v] in
/-- The ordered eigenbasis and ordinary ratios at a separating fibre element. -/
theorem ordinary_ratios_of_separation
    (π : G →* Q) (q : Q)
    (ρ : f → G →* GL (Fin 2) K) (H : v → Subgroup G) (M : v → f → GL (Fin 2) K)
    (χloc : (j : v) → H j → f → K)
    (hlocal : ∀ j (g : H j) i, let C := ((M j i)⁻¹ * ρ i g.val * M j i).val
      C 0 0 = χloc j g i ∧ C 1 0 = 0)
    (sep : ∃ τ : G, π τ = q ∧ ∀ j i,
      τ ∉ ordinaryLineStabilizer (ρ i) (K ∙ (M j i).val.col 0))
    (e : T →+* (f → K)) (φ : T →+* W) (tr det : G → T) (α δ : G →* Tˣ)
    (hgap : ∀ g, π g = q → IsUnit ((α g : T) - δ g))
    (ht : ∀ g, φ (tr g) = φ (α g) + φ (δ g))
    (hd : ∀ g, φ (det g) = φ (α g) * φ (δ g))
    (htr : ∀ g i, (ρ i g).val.trace = e (tr g) i)
    (hdet : ∀ g i, (ρ i g).val.det = e (det g) i) :
    ∃ (τ : G) (x y : Tˣ) (U : GL (Fin 2) (f → K)) (r : v → (f → K)ˣ),
      let D (g : G) := (U⁻¹).val * Matrix.piRingEquiv.symm (fun i ↦ (ρ i g).val) * U.val
      π τ = q ∧ D τ = !![e x,0;0,e y] ∧ IsUnit ((x:T)-y) ∧
        φ x = φ (α τ) ∧ φ y = φ (δ τ) ∧
        ∀ j (g : H j), D g.val 0 1 = ↑(r j) * (χloc j g - D g.val 0 0) := by
  classical
  obtain ⟨τ, hτ, hmove⟩ := sep
  obtain ⟨x,y,U,hxy,hx,hy,hU,hunits⟩ := ordered_family_basis ρ τ M
    hmove e φ _ _ _ _ (hgap τ hτ) (ht τ) (hd τ) (htr τ) (hdet τ)
  let localBasis (j : v) := (GeneralLinearGroup.piEquiv (fun _ : f ↦ K)).symm (M j)
  let N (j : v) := U⁻¹ * localBasis j
  let r (j : v) := (hunits j 0).unit / (hunits j 1).unit
  refine ⟨τ,x,y,U,r,hτ,hU,hxy,hx,hy,?_⟩
  intro j g
  let A := (GeneralLinearGroup.piEquiv (fun _ : f ↦ K)).symm (fun i ↦ ρ i g.val)
  let C := (localBasis j)⁻¹ * A * localBasis j
  let D := U⁻¹ * A * U
  have h00 : C.val 0 0 = χloc j g := funext fun i ↦ (hlocal j g i).1
  have h10 : C.val 1 0 = 0 := funext fun i ↦ (hlocal j g i).2
  have heq : D.val * (N j).val = (N j).val * C.val := by
    change (D * N j).val = (N j * C).val
    congr 1
    simp [D,N,C,mul_assoc]
  have hline := congrArg (fun X : Matrix (Fin 2) (Fin 2) (f → K) ↦ X 0 0) heq
  change (D.val * (N j).val) 0 0 = ((N j).val * C.val) 0 0 at hline
  have hcol : (D.val * (N j).val) 0 0 = χloc j g * (N j).val 0 0 := hline.trans (by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, mul_zero, add_zero, mul_comm])
  exact ordinary_upperRight (hunits j 1).unit rfl hcol

/-- Proposition 9.3 and (111)–(116) on a finite family. The fibre and the global
eigenbasis are chosen once for all local lines. The units in the conclusion are
the ratios of the two ordinary coordinates in this basis. -/
theorem separated_ordinary_ratios
    (π : G →* Q) (hπ : Function.Surjective π) (q : Q)
    (ρ : f → G →* GL (Fin 2) K) (H : v → Subgroup G) (M : v → f → GL (Fin 2) K)
    (χloc : (j : v) → H j → f → K)
    (hlocal : ∀ j (g : H j) i, let C := ((M j i)⁻¹ * ρ i g.val * M j i).val
      C 0 0 = χloc j g i ∧ C 1 0 = 0)
    (cm : Set f)
    (hcm : ∀ i ∈ cm, ∀ j g, π g = q →
      g ∉ ordinaryLineStabilizer (ρ i) (K ∙ (M j i).val.col 0))
    (hirr : ∀ i ∉ cm, ∀ J : Subgroup G, J.FiniteIndex → ∀ L : Submodule K (Fin 2 → K),
      (∀ g ∈ J, ∀ x ∈ L, (ρ i g).val *ᵥ x ∈ L) → L = ⊥ ∨ L = ⊤)
    (e : T →+* (f → K)) (φ : T →+* W) (tr det : G → T) (α δ : G →* Tˣ)
    (hgap : ∀ g, π g = q → IsUnit ((α g : T) - δ g))
    (ht : ∀ g, φ (tr g) = φ (α g) + φ (δ g))
    (hd : ∀ g, φ (det g) = φ (α g) * φ (δ g))
    (htr : ∀ g i, (ρ i g).val.trace = e (tr g) i)
    (hdet : ∀ g i, (ρ i g).val.det = e (det g) i) :
    ∃ (τ : G) (x y : Tˣ) (U : GL (Fin 2) (f → K)) (r : v → (f → K)ˣ),
      let D (g : G) := (U⁻¹).val * Matrix.piRingEquiv.symm (fun i ↦ (ρ i g).val) * U.val
      π τ = q ∧ D τ = !![e x,0;0,e y] ∧ IsUnit ((x:T)-y) ∧
        φ x = φ (α τ) ∧ φ y = φ (δ τ) ∧
        ∀ j (g : H j), D g.val 0 1 = ↑(r j) * (χloc j g - D g.val 0 0) := by
  exact ordinary_ratios_of_separation π q ρ H M χloc hlocal
    (ordinary_columns_separated π hπ q ρ M cm hcm hirr) e φ tr det α δ hgap ht hd htr hdet

end ERH.DKRibet
