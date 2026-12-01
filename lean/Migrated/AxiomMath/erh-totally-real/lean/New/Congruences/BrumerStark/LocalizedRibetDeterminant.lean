import New.Congruences.BrumerStark.AuxiliaryHilbertAttachment
import New.Congruences.BrumerStark.HilbertRibetSeparator
import New.Congruences.BrumerStark.OrdinaryRibetFrame
import New.Congruences.BrumerStark.RibetComponentPresentation

/-! # The determinant test on the ordinary character component

The source is a family of T2's localized stabilized points at the prescribed precision.
The class construction chooses the representations, separating basis and local ratios.
Ray reciprocity and the determinant readings refer to the quotient in precisely that basis.
-/

namespace ERH.DKRibet

open New Matrix Submodule LinearMap TensorProduct New.OddPart.RitterWeiss
open NumberField DedekindZetaZeroFree.AbelianQuotient New.BrumerStark
open scoped MonoidAlgebra

variable {F B R : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
  {p : ℕ} [Fact p.Prime] [CommRing B] [CommRing R] {s : ℕ}

/-- Fixed-weight arithmetic inputs. The row comparison on the Tate source, the Artin
map, and the loss readings are separate from the T2 congruence and the Hilbert attachment.
The test supplies the upper determinant inclusion required by the character-index step. -/
inductive OrdinaryRibetTest (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    (p weight d : ℕ) [Fact p.Prime] (level : Ideal (𝓞 F)) (hn : level ≠ 0)
    (ι : PadicAlgCl p →+* ℂ) (residual : RayIdealClass F level hn →* PadicAlgCl p)
    (characters : Set (RayIdealClass F level hn →* PadicAlgCl p))
    (selected : (RayIdealClass F level hn →* PadicAlgCl p) × (Ideal (𝓞 F) → PadicAlgCl p))
    (proj : B →+* R) (matrix : Matrix (Fin s) (Fin s) B) (θ : B) : Prop where
  | of_family {f v T W Q S Δ L₀ L₁ G₀ G₁ : Type} [Finite f] [Fintype v] [DecidableEq v]
    [Group Q] [Finite Q] [CommRing T] [HenselianLocalRing T] [Algebra R T] [Algebra ℤ_[p] T]
    [TopologicalSpace T] [CompactSpace T] [CommRing W] [Nontrivial W] [TopologicalSpace W]
    [T2Space W] [Algebra R W] [Algebra T (f → PadicAlgCl p)] [Algebra R (f → PadicAlgCl p)]
    [IsScalarTower R T (f → PadicAlgCl p)] [IsScalarTower ℤ_[p] T (f → PadicAlgCl p)]
    [CommRing S] [Algebra S R] [CommGroup Δ] [Algebra ℤ[Δ] S] [Algebra.IsEpi ℤ[Δ] S]
    [AddCommGroup L₀] [Module S L₀] [AddCommGroup L₁] [Module S L₁]
    [AddCommGroup G₀] [Module S G₀] [AddCommGroup G₁] [Module S G₁]
    (H : LocalizedHeckeFamily (F := F) (p := p) (n := level) (hn := hn) ι weight residual f)
    (over_family : ∀ i, H.character i ∈ characters)
    (occurs : ∃ i, H.character i = selected.1 ∧ ∀ m ≠ 0, H.coeff i m = selected.2 m)
    (bad : Finset (FinPlace F)) (hbad : CoversHilbertLevel level p bad)
    (prime : v → FinPlace F) (hp : ∀ j, p ∣ (prime j).q) (A : v → ClosurePlace)
    (hA : ∀ j, IsPlaceOver (A j) (prime j))
    (π : Gal(Ω/F) →* Q) (hπ : Function.Surjective π) (q : Q)
    (φ : T →ₐ[R] W) (he : Continuous (algebraMap T (f → PadicAlgCl p))) (hφ : Continuous φ)
    (δ : Gal(Ω/F) →* Tˣ) (hαδ : Continuous fun g ↦ φ ((cyclotomicCharIn (Γ := Gal(Ω/F)) T Ω p ^ (weight - 1)) g) + φ (δ g))
    (hδ : Continuous fun g ↦ algebraMap T (f → PadicAlgCl p) (↑(δ g)⁻¹ : T))
    (hψ : ∀ g i, algebraMap T (f → PadicAlgCl p) (δ g) i = H.nebentype i g)
    (hgap : ∀ g, π g = q → IsUnit (((cyclotomicCharIn (Γ := Gal(Ω/F)) T Ω p ^ (weight - 1)) g : T) - δ g))
    (hecke : FinPlace F → T)
    (heig : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ i, algebraMap T (f → PadicAlgCl p) (hecke v) i = H.reading i v)
    (hcong : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ B : ClosurePlace, IsPlaceOver B v →
      ∀ g : Gal(Ω/F), IsFrob B v.q g → φ (hecke v) = φ ((cyclotomicCharIn (Γ := Gal(Ω/F)) T Ω p ^ (weight - 1)) g) + φ (δ g))
    (Up : v → Tˣ) (hUp : ∀ j i, algebraMap T (f → PadicAlgCl p) (Up j) i = H.reading i (prime j))
    (hram : ∀ j, φ (Up j) = 1)
    (I : Set Gal(Ω/F))
    (hcoeff : ∀ t : T, ∃ c : R, φ t = φ (algebraMap R T c))
    (hinj : Function.Injective (algebraMap T (f → PadicAlgCl p)))
    (P : TateSquare S L₀ L₁ G₀ G₁) (ray : Gal(Ω/F) →* Δ) (hray : Function.Surjective ray)
    (χ : Gal(Ω/F) →* Sˣ) (hχ : ∀ g, algebraMap ℤ[Δ] S (MonoidAlgebra.of ℤ Δ (ray g)) = (χ g : S))
    (hχδ : ∀ g, algebraMap R T (algebraMap S R (χ g : S)) = (↑(δ g)⁻¹ : T))
    (cols : Fin s → R ⊗[S] Nabla P) (hcols : span R (Set.range cols) = ⊤)
    (rows : ∀ i, (proj.mapMatrix matrix) i ∈ New.Selmer.relations R cols)
    (comparison : ∀ X : OrdinaryRibetFrame F f v p,
      X.IsClass (R := R) weight bad (H.nebentype) H.reading π q A φ.toRingHom I d δ →
        Nonempty (X.TateComparison P ray χ A φ.toRingHom I d δ) ∧
        Nonempty (OrdinaryColumnReadings (R := R) X.lattice (X.loss φ.toRingHom I d) φ (Ideal.span {proj θ}))) :
    OrdinaryRibetTest F p weight d level hn ι residual characters selected proj matrix θ

/-- DK §9 on the chosen component. No independent class, surjection, or upper Fitting
inclusion is an argument. The rows are tested on the quotient supplied by (121)–(123). -/
theorem OrdinaryRibetTest.det_mem_of_family {weight d : ℕ} {level : Ideal (𝓞 F)} {hn : level ≠ 0}
    {ι : PadicAlgCl p →+* ℂ} {residual : RayIdealClass F level hn →* PadicAlgCl p}
    {characters : Set (RayIdealClass F level hn →* PadicAlgCl p)}
    {selected : (RayIdealClass F level hn →* PadicAlgCl p) × (Ideal (𝓞 F) → PadicAlgCl p)} {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : OrdinaryRibetTest F p weight d level hn ι residual characters selected proj matrix θ)
    (hk : 2 < weight) (hweight : (p^d).totient ∣ weight - 1)
    (source : ∀ η ∈ characters, LocalizedAttachmentFor ι weight η residual) :
    proj matrix.det ∈ Ideal.span {proj θ} := by
  classical
  cases test with
  | of_family H over_family _ bad hbad prime hp A hA π hπ q φ he hφ δ hαδ hδ
      hψ hgap hecke heig hcong Up hUp hram I hcoeff hinj P ray hray χ hχ hχδ cols hcols rows compare =>
    let ρ := fun i ↦ (source _ (over_family i) (H.point i) bad hbad).choose
    have hρ := fun i ↦ (source _ (over_family i) (H.point i) bad hbad).choose_spec
    obtain ⟨τ,U,r,hrep,hτ,hcont,hzero,hκ,hI,hl,hgen,hmap⟩ :=
      hilbert_ordinary_class_of_separator bad (H.nebentype) H.reading ρ hρ prime hp A hA π q
        φ.toRingHom he hφ δ hαδ hδ hψ hgap (fun M _ tr htr cong ↦ exists_hilbert_ribet_separator
          (by omega) H.character hρ prime hp A hA π hπ q M _ φ.toRingHom tr _ δ htr cong hgap) hecke heig hcong Up hUp hram I d hweight hcoeff
    let X : OrdinaryRibetFrame _ _ _ p := ⟨ρ,τ,U,r⟩
    obtain ⟨⟨C⟩,⟨readings⟩⟩ := compare X ⟨hrep,hτ,hcont,hzero,hκ,hI,hl,hgen⟩
    obtain ⟨β,hβ,-,-⟩ := hmap P ray hray χ hχ hχδ C.gap C.gap_eq C.places C.artin
      C.surjective C.equivariant C.unramified C.lift C.projection C.snake
    let : Module.Finite R _ := Module.Finite.of_fg_top
      ⟨Finset.univ.image cols, by simpa using hcols⟩
    let : Module.Finite R (X.lattice ⧸ X.loss φ.toRingHom I d) := Module.Finite.of_surjective β hβ
    exact ribet_det_mem_of_surjection matrix θ proj β hβ cols hcols rows (readings.fitt_le hinj)

/-- A source uniform over levels and characters supplies the constituents of this family. -/
theorem OrdinaryRibetTest.det_mem_at_weight {weight d : ℕ} {level : Ideal (𝓞 F)} {hn : level ≠ 0}
    {ι : PadicAlgCl p →+* ℂ} {residual : RayIdealClass F level hn →* PadicAlgCl p}
    {characters : Set (RayIdealClass F level hn →* PadicAlgCl p)}
    {selected : (RayIdealClass F level hn →* PadicAlgCl p) × (Ideal (𝓞 F) → PadicAlgCl p)} {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : OrdinaryRibetTest F p weight d level hn ι residual characters selected proj matrix θ)
    (hk : 2 < weight) (hweight : (p^d).totient ∣ weight - 1)
    (source : LocalizedAttachmentAtWeight F p weight) :
    proj matrix.det ∈ Ideal.span {proj θ} := by
  apply test.det_mem_of_family hk hweight
  intro η hη a pt
  exact source pt

/-- Apply the all-weight source to the weight of this test. -/
theorem OrdinaryRibetTest.det_mem_of_attachment {weight d : ℕ} {level : Ideal (𝓞 F)} {hn : level ≠ 0}
    {ι : PadicAlgCl p →+* ℂ} {residual : RayIdealClass F level hn →* PadicAlgCl p}
    {characters : Set (RayIdealClass F level hn →* PadicAlgCl p)}
    {selected : (RayIdealClass F level hn →* PadicAlgCl p) × (Ideal (𝓞 F) → PadicAlgCl p)} {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : OrdinaryRibetTest F p weight d level hn ι residual characters selected proj matrix θ)
    (hk : 2 < weight) (hweight : (p^d).totient ∣ weight - 1)
    (source : LocalizedAttachmentInput F p) :
    proj matrix.det ∈ Ideal.span {proj θ} :=
  test.det_mem_at_weight hk hweight fun point ↦ source hk point

/-- Specialize the compact global and ordinary family at the Ribet points. -/
theorem OrdinaryRibetTest.det_mem {weight d : ℕ} {level : Ideal (𝓞 F)} {hn : level ≠ 0}
    {ι : PadicAlgCl p →+* ℂ} {residual : RayIdealClass F level hn →* PadicAlgCl p}
    {characters : Set (RayIdealClass F level hn →* PadicAlgCl p)}
    {selected : (RayIdealClass F level hn →* PadicAlgCl p) × (Ideal (𝓞 F) → PadicAlgCl p)} {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : OrdinaryRibetTest F p weight d level hn ι residual characters selected proj matrix θ)
    (hk : 2 < weight) (hweight : (p^d).totient ∣ weight - 1) (G : StabilizedGlobalInput F p)
    (ord : StabilizedOrdinaryInput F p G) (irr : StabilizedIrreducibilityInput F p G) :
    proj matrix.det ∈ Ideal.span {proj θ} :=
  test.det_mem_of_attachment hk hweight (LocalizedAttachmentInput.of_global G ord irr)

end ERH.DKRibet
