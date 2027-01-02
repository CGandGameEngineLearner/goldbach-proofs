import Mathlib
import Conjectures.LanglandsBridges.V4WeilTraceCoefficientDescent
import Conjectures.LanglandsBridges.V4FiniteTraceWindowCoherence
import Conjectures.LanglandsBridges.V4BoundedExcursionWeilReconstruction

/-!
Trace and Weil-parameter untwisting pipeline for `V4WeilTraceDegreeUntwisting`.

Given a central Weil 1-cocycle `η : Γ → L` on `W` that is trivial on `gm`,
and locally twisted-conjugates `(η g)⁻¹ * T u (shift v * z v)` to `T u (z v)`
on `fr v`, this module transforms any `windows (fun v => shift v * z v)` datum
into a `windows z` datum via:
  `V4WeilTraceCoefficientDescent` → `V4FiniteTraceWindowCoherence`
  → `V4BoundedExcursionWeilReconstruction` → `ρ g := (η g)⁻¹ * ρ' g`.
-/

namespace V4WTDU
noncomputable section

open scoped Classical

section MatrixPerm
variable {Γ : Type} [Group Γ] {k : Type} {n : ℕ}

def actMat (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (a : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)

lemma actMat_one_g (τ : Γ →* Equiv.Perm (Fin n)) (a : Matrix (Fin n) (Fin n) k) :
    actMat τ 1 a = a := by
  ext i j
  simp [actMat]

lemma actMat_comp (τ : Γ →* Equiv.Perm (Fin n)) (g h : Γ) (a : Matrix (Fin n) (Fin n) k) :
    actMat τ (g * h) a = actMat τ g (actMat τ h a) := by
  ext i j
  simp [actMat, map_mul, mul_inv_rev]

variable [Field k]

def pmMat (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => if i = τ g j then 1 else 0

lemma pmMat_one (τ : Γ →* Equiv.Perm (Fin n)) : pmMat (k := k) τ 1 = 1 := by
  ext i j
  simp [pmMat, Matrix.one_apply]

lemma pmMat_mul (τ : Γ →* Equiv.Perm (Fin n)) (g h : Γ) :
    pmMat (k := k) τ (g * h) = pmMat (k := k) τ g * pmMat (k := k) τ h := by
  ext i j
  simp only [pmMat, Matrix.mul_apply, Matrix.of_apply, map_mul, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ h j)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

lemma actMat_mul_pm (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (a : Matrix (Fin n) (Fin n) k) :
    actMat τ g a * pmMat τ g = pmMat τ g * a := by
  ext i j
  simp only [actMat, pmMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (τ g j)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (τ g⁻¹ i)]
    · simp
    · intro b _ hb
      have hne : i ≠ τ g b := by
        intro h
        apply hb
        have h2 : τ g⁻¹ (τ g b) = b := by simp
        rw [h, h2]
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro b _ hb
    simp [hb]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma actMat_mul (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (a b : Matrix (Fin n) (Fin n) k) :
    actMat τ g (a * b) = actMat τ g a * actMat τ g b := by
  ext i j
  simp only [actMat, Matrix.mul_apply, Matrix.of_apply]
  exact (Equiv.sum_comp (τ g⁻¹) fun x => a (τ g⁻¹ i) x * b x (τ g⁻¹ j)).symm

lemma actMat_one (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) :
    actMat (k := k) τ g 1 = 1 := by
  ext i j
  simp [actMat, Matrix.one_apply]

lemma actMat_inv_eq (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (a b : (Matrix (Fin n) (Fin n) k)ˣ)
    (h : b.val = actMat τ g a.val) : b.inv = actMat τ g a.inv := by
  have hm : b.val * actMat τ g a.inv = 1 := by
    rw [h, ← actMat_mul, a.val_inv, actMat_one]
  calc b.inv = b.inv * 1 := (mul_one _).symm
    _ = b.inv * (b.val * actMat τ g a.inv) := by rw [hm]
    _ = (b.inv * b.val) * actMat τ g a.inv := (mul_assoc _ _ _).symm
    _ = actMat τ g a.inv := by rw [b.inv_val, one_mul]

end MatrixPerm

section WeilSubgroup
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
  [Algebra (RatFunc (ZMod p)) F]

abbrev GalF (F : Type) [Field F] := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

def isConst (p : ℕ) {F : Type} [Field F] (x : AlgebraicClosure F) : Prop :=
  ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x

def gmSet (p : ℕ) (F : Type) [Field F] : Set (GalF F) :=
  {g | ∀ x, isConst p x → g x = x}

def weilSet (p : ℕ) (F : Type) [Field F] : Set (GalF F) :=
  {g | ∃ d : ℕ, (∀ x, isConst p x → g x = x ^ (p ^ d)) ∨
    (∀ x, isConst p x → g⁻¹ x = x ^ (p ^ d))}

lemma isConst_map {p : ℕ} {F : Type} [Field F] (g : GalF F) {x : AlgebraicClosure F}
    (hx : isConst p x) : isConst p (g x) := by
  rcases hx with ⟨d, hd, hxd⟩
  exact ⟨d, hd, by rw [← map_pow, hxd]⟩

lemma isConst_pow {p : ℕ} {F : Type} [Field F] {x : AlgebraicClosure F}
    (hx : isConst p x) (k : ℕ) : isConst p (x ^ k) := by
  rcases hx with ⟨d, hd, hxd⟩
  exact ⟨d, hd, by rw [← pow_mul, mul_comm, pow_mul, hxd]⟩

lemma frob_pow_inj {R : Type*} [CommRing R] [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (d : ℕ) : Function.Injective (fun x : R => x ^ (p ^ d)) := by
  induction d with
  | zero =>
    intro x y h
    simpa using h
  | succ d ih =>
    intro x y h
    apply ih
    have h' : (x ^ p ^ d) ^ p = (y ^ p ^ d) ^ p := by
      simpa [pow_succ, pow_mul] using h
    exact frobenius_inj R p h'

lemma charP_F : CharP F p :=
  CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p (Fact.out : p.Prime).ne_zero

lemma charP_B : CharP (AlgebraicClosure F) p := by
  have : CharP F p := charP_F p F
  exact CharP.of_ringHom_of_ne_zero (algebraMap F (AlgebraicClosure F)) p (Fact.out : p.Prime).ne_zero

def gmSubgroup : Subgroup (GalF F) where
  carrier := gmSet p F
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb x hx => by
    rw [AlgEquiv.mul_apply, hb x hx, ha x hx]
  inv_mem' := fun ha x hx => by
    have h1 := ha x hx
    exact (AlgEquiv.symm_apply_eq _).mpr h1.symm

lemma weil_mul_mem {a b : GalF F}
    (ha : a ∈ weilSet p F) (hb : b ∈ weilSet p F) : a * b ∈ weilSet p F := by
  have : CharP (AlgebraicClosure F) p := charP_B p F
  rcases ha with ⟨d₁, h₁ | h₁⟩ <;> rcases hb with ⟨d₂, h₂ | h₂⟩
  · refine ⟨d₁ + d₂, Or.inl fun x hx => ?_⟩
    rw [AlgEquiv.mul_apply, h₂ x hx, h₁ _ (isConst_pow hx _), ← pow_mul, ← pow_add, add_comm]
  · by_cases hle : d₂ ≤ d₁
    · refine ⟨d₁ - d₂, Or.inl fun x hx => ?_⟩
      have hinv := h₂ (b x) (isConst_map b hx)
      have hb_eq : x = (b x) ^ (p ^ d₂) := by simpa using hinv
      rw [AlgEquiv.mul_apply, h₁ _ (isConst_map b hx)]
      conv_rhs => rw [hb_eq]
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
    · have hlt : d₁ < d₂ := Nat.lt_of_not_ge hle
      refine ⟨d₂ - d₁, Or.inr fun x hx => ?_⟩
      have h1 : (a * b)⁻¹ x = b⁻¹ (a⁻¹ x) := by rw [mul_inv_rev]; rfl
      rw [h1, h₂ _ (isConst_map a⁻¹ hx)]
      have hainv : a (a⁻¹ x) = (a⁻¹ x) ^ (p ^ d₁) := h₁ _ (isConst_map a⁻¹ hx)
      have hx_eq : x = (a⁻¹ x) ^ (p ^ d₁) := by simpa using hainv
      conv_rhs => rw [hx_eq]
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hlt.le]
  · by_cases hle : d₁ ≤ d₂
    · refine ⟨d₂ - d₁, Or.inl fun x hx => ?_⟩
      rw [AlgEquiv.mul_apply, h₂ x hx]
      apply frob_pow_inj p d₁
      dsimp only
      have hy := h₁ (a (x ^ (p ^ d₂))) (isConst_map a (isConst_pow hx _))
      have heq : x ^ (p ^ d₂) = (a (x ^ (p ^ d₂))) ^ (p ^ d₁) := by simpa using hy
      rw [← heq, ← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
    · have hlt : d₂ < d₁ := Nat.lt_of_not_ge hle
      refine ⟨d₁ - d₂, Or.inr fun x hx => ?_⟩
      have h1 : (a * b)⁻¹ x = b⁻¹ (a⁻¹ x) := by rw [mul_inv_rev]; rfl
      rw [h1]
      apply frob_pow_inj p d₂
      dsimp only
      have hbx : b (b⁻¹ (a⁻¹ x)) = (b⁻¹ (a⁻¹ x)) ^ (p ^ d₂) :=
        h₂ _ (isConst_map b⁻¹ (isConst_map a⁻¹ hx))
      have heq : a⁻¹ x = (b⁻¹ (a⁻¹ x)) ^ (p ^ d₂) := by simpa using hbx
      rw [← heq, h₁ x hx, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
  · refine ⟨d₁ + d₂, Or.inr fun x hx => ?_⟩
    have h1 : (a * b)⁻¹ x = b⁻¹ (a⁻¹ x) := by rw [mul_inv_rev]; rfl
    rw [h1, h₁ x hx, h₂ _ (isConst_pow hx _), ← pow_mul, ← pow_add, add_comm]

def weilSubgroup : Subgroup (GalF F) where
  carrier := weilSet p F
  one_mem' := ⟨0, Or.inl fun x _ => by simp⟩
  mul_mem' := fun ha hb => weil_mul_mem p F ha hb
  inv_mem' := fun ha => by
    rcases ha with ⟨d, h | h⟩
    · exact ⟨d, Or.inr fun x hx => by simpa using h x hx⟩
    · exact ⟨d, Or.inl fun x hx => h x hx⟩

lemma gm_le_weil : gmSubgroup p F ≤ weilSubgroup p F :=
  fun _ hg => ⟨0, Or.inl fun x hx => by simpa using hg x hx⟩

omit [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] in
lemma gm_normal : (gmSubgroup p F).Normal := by
  constructor
  intro n hn g
  change g * n * g⁻¹ ∈ gmSet p F
  intro x hx
  have h1 : (g * n * g⁻¹) x = g (n (g⁻¹ x)) := rfl
  rw [h1, hn _ (isConst_map g⁻¹ hx)]
  simp

include p in
lemma galF_compactSpace : CompactSpace (GalF F) := by
  have : CharP F p := charP_F p F
  have : CharP (AlgebraicClosure F) p := charP_B p F
  let S := separableClosure F (AlgebraicClosure F)
  have : CharP S p := CharP.of_ringHom_of_ne_zero (algebraMap F S) p (Fact.out : p.Prime).ne_zero
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  let r : GalF F →* (S ≃ₐ[F] S) := AlgEquiv.restrictNormalHom (F := F) (K₁ := AlgebraicClosure F) S
  have hr_surj : Function.Surjective r := fun σ =>
    ⟨σ.liftNormal (AlgebraicClosure F), by
      ext x
      exact (AlgEquiv.restrictNormal_commutes (σ.liftNormal (AlgebraicClosure F)) S x).trans
        (AlgEquiv.liftNormal_commutes σ (AlgebraicClosure F) x)⟩
  have hr_inj : Function.Injective r := by
    intro g₁ g₂ h
    ext x
    obtain ⟨e, y, hy⟩ := IsPurelyInseparable.pow_mem S p x
    have hEq : g₁ (x ^ p ^ e) = g₂ (x ^ p ^ e) := by
      have h1 : (r g₁ y : AlgebraicClosure F) = (r g₂ y : AlgebraicClosure F) :=
        congrArg (fun f => (f y : AlgebraicClosure F)) h
      have h2 : g₁ (y : AlgebraicClosure F) = g₂ (y : AlgebraicClosure F) :=
        (AlgEquiv.restrictNormal_commutes g₁ S y).symm.trans
          (h1.trans (AlgEquiv.restrictNormal_commutes g₂ S y))
      simpa [← hy] using h2
    apply frob_pow_inj p e
    dsimp only
    rw [← map_pow, ← map_pow]
    exact hEq
  let e : GalF F ≃* (S ≃ₐ[F] S) := MulEquiv.ofBijective r ⟨hr_inj, hr_surj⟩
  have hcont : Continuous e.symm := by
    apply continuous_of_continuousAt_one e.symm
    rw [continuousAt_def, map_one]
    intro N hN
    rw [krullTopology_mem_nhds_one_iff] at hN
    obtain ⟨L, hLfd, hLN⟩ := hN
    have : FiniteDimensional F L := hLfd
    let b := Module.finBasis F L
    have hex : ∀ i, ∃ d : ℕ, ∃ y : S, (y : AlgebraicClosure F) = (b i : AlgebraicClosure F) ^ (p ^ d) :=
      fun i => IsPurelyInseparable.pow_mem S p (b i : AlgebraicClosure F)
    choose d y hy using hex
    let L' : IntermediateField F S := IntermediateField.adjoin F (Set.range y)
    have hL'fd : FiniteDimensional F L' :=
      IntermediateField.finiteDimensional_adjoin fun z hz => Algebra.IsIntegral.isIntegral z
    have hopen : IsOpen (L'.fixingSubgroup : Set (S ≃ₐ[F] S)) :=
      IntermediateField.fixingSubgroup_isOpen L'
    rw [mem_nhds_iff]
    refine ⟨(L'.fixingSubgroup : Set (S ≃ₐ[F] S)), ?_, hopen, L'.fixingSubgroup.one_mem⟩
    intro σ hσ
    apply hLN
    change e.symm σ ∈ L.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    have hbasis : ∀ i, e.symm σ (b i : AlgebraicClosure F) = (b i : AlgebraicClosure F) := by
      intro i
      apply frob_pow_inj p (d i)
      dsimp only
      rw [← map_pow, ← hy i]
      have hcomm : e.symm σ (y i : AlgebraicClosure F) = (r (e.symm σ) (y i) : AlgebraicClosure F) :=
        (AlgEquiv.restrictNormal_commutes (e.symm σ) S (y i)).symm
      rw [hcomm]
      have hre : r (e.symm σ) = σ := e.apply_symm_apply σ
      rw [hre]
      have hfix : σ (y i) = y i :=
        hσ ⟨y i, IntermediateField.subset_adjoin F (Set.range y) ⟨i, rfl⟩⟩
      rw [hfix]
    have hlin : (e.symm σ).toLinearMap.comp L.toSubmodule.subtype = L.toSubmodule.subtype := by
      apply b.ext
      intro i
      exact hbasis i
    exact congrArg (fun f => f ⟨z, hz⟩) hlin
  exact isCompact_univ_iff.mp (by
    rw [← Set.range_eq_univ.mpr e.symm.surjective]
    exact isCompact_range hcont)

omit [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] in
lemma gm_isClosed : IsClosed (gmSet p F) := by
  have heq : gmSet p F = ⋂ x : {x : AlgebraicClosure F // isConst p x},
      {g : GalF F | g x.val = x.val} := by
    ext g; simp [gmSet]
  rw [heq]
  apply isClosed_iInter
  rintro ⟨x, _⟩
  have h1 : {g : GalF F | g x = x} =
      (IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))).fixingSubgroup := by
    ext g
    constructor
    · intro hg y
      have hhom : g.toAlgHom.comp (IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))).val =
          (IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))).val := by
        apply IntermediateField.adjoin_algHom_ext
        rintro z rfl
        exact hg
      exact DFunLike.congr_fun hhom y
    · intro hg
      exact hg ⟨x, IntermediateField.subset_adjoin F _ rfl⟩
  rw [h1]
  have : FiniteDimensional F (IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  exact IntermediateField.fixingSubgroup_isClosed _

lemma gm_isCompact : IsCompact ((gmSubgroup p F).subgroupOf (weilSubgroup p F) : Set (weilSubgroup p F)) := by
  have : CompactSpace (GalF F) := galF_compactSpace p F
  have hcomp_all : IsCompact (gmSet p F) := (gm_isClosed p F).isCompact
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : Subtype.val '' (((gmSubgroup p F).subgroupOf (weilSubgroup p F) : Subgroup (weilSubgroup p F)) :
      Set (weilSubgroup p F)) = gmSet p F := by
    ext g
    constructor
    · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
    · intro hg; exact ⟨⟨g, gm_le_weil p F hg⟩, hg, rfl⟩
  convert hcomp_all using 1

lemma exists_const_ne_pow {d : ℕ} (hd : 0 < d) :
    ∃ x : AlgebraicClosure F, isConst p x ∧ x ^ (p ^ d) ≠ x := by
  have : CharP (AlgebraicClosure F) p := charP_B p F
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hlt : p ^ d < p ^ (d + 1) := Nat.pow_lt_pow_right hp (Nat.lt_succ_self d)
  let P : Polynomial (AlgebraicClosure F) := Polynomial.X ^ (p ^ (d + 1)) - Polynomial.X
  have hder : Polynomial.derivative P = -1 := by
    simp only [P, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hd0 : ((p ^ (d + 1) : ℕ) : AlgebraicClosure F) = 0 := by
      rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p]
      exact dvd_pow_self p (Nat.succ_ne_zero d)
    simp [hd0]
  have hsep : P.Separable := ⟨0, -1, by simp [hder]⟩
  have hcard : P.roots.toFinset.card = p ^ (d + 1) := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)]
    have hdeg1 : (Polynomial.X : Polynomial (AlgebraicClosure F)).natDegree <
        ((Polynomial.X : Polynomial (AlgebraicClosure F)) ^ (p ^ (d + 1))).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact Nat.one_lt_pow (Nat.succ_ne_zero d) hp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
  let Q : Polynomial (AlgebraicClosure F) := Polynomial.X ^ (p ^ d) - Polynomial.X
  have hQne : Q ≠ 0 := by
    intro h0
    have hdeg1 : (Polynomial.X : Polynomial (AlgebraicClosure F)).natDegree <
        ((Polynomial.X : Polynomial (AlgebraicClosure F)) ^ (p ^ d)).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact Nat.one_lt_pow hd.ne' hp
    have hdegQ : Q.natDegree = p ^ d := by
      dsimp only [Q]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
    rw [h0, Polynomial.natDegree_zero] at hdegQ
    exact (Nat.pow_pos (Fact.out : p.Prime).pos).ne' hdegQ.symm
  have hcardQ : Q.roots.toFinset.card ≤ p ^ d := by
    calc Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ p ^ d := by
        have hdeg1 : (Polynomial.X : Polynomial (AlgebraicClosure F)).natDegree <
            ((Polynomial.X : Polynomial (AlgebraicClosure F)) ^ (p ^ d)).natDegree := by
          rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
          exact Nat.one_lt_pow hd.ne' hp
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
  have hnot : ¬ (P.roots.toFinset ⊆ Q.roots.toFinset) := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hxP, hxQ⟩ := Finset.not_subset.mp hnot
  have hxP' : x ^ (p ^ (d + 1)) = x := by
    have h := (Polynomial.mem_roots (by
      intro h0; rw [h0, Polynomial.roots_zero] at hxP; simp at hxP)).mp (Multiset.mem_toFinset.mp hxP)
    simpa [P, sub_eq_zero] using h
  have hxQ' : x ^ (p ^ d) ≠ x := by
    intro heq
    apply hxQ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne]
    simpa [Q, sub_eq_zero] using heq
  exact ⟨x, ⟨d + 1, Nat.succ_pos d, hxP'⟩, hxQ'⟩

lemma weil_deg_unique {d₁ d₂ : ℕ} {g : GalF F}
    (h1 : ∀ x, isConst p x → g x = x ^ (p ^ d₁))
    (h2 : ∀ x, isConst p x → g x = x ^ (p ^ d₂)) : d₁ = d₂ := by
  have : CharP (AlgebraicClosure F) p := charP_B p F
  by_contra hne
  wlog hlt : d₁ < d₂ generalizing d₁ d₂
  · exact this h2 h1 (Ne.symm hne) (by omega)
  obtain ⟨x, hx, hxn⟩ := exists_const_ne_pow p F (by omega : 0 < d₂ - d₁)
  have heq : x ^ (p ^ d₁) = x ^ (p ^ d₂) := (h1 x hx).symm.trans (h2 x hx)
  have heq' : x ^ (p ^ d₁) = (x ^ (p ^ (d₂ - d₁))) ^ (p ^ d₁) := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]; exact heq
  exact hxn (frob_pow_inj p d₁ heq').symm

lemma weil_deg_sign_excl {d₁ d₂ : ℕ} {g : GalF F}
    (h1 : ∀ x, isConst p x → g x = x ^ (p ^ d₁))
    (h2 : ∀ x, isConst p x → g⁻¹ x = x ^ (p ^ d₂)) : d₁ = 0 ∧ d₂ = 0 := by
  have h12 : ∀ x : AlgebraicClosure F, isConst p x → x ^ (p ^ (d₁ + d₂)) = x := by
    intro x hx
    have ha := h1 (g⁻¹ x) (isConst_map g⁻¹ hx)
    have hgx : g (g⁻¹ x) = x := AlgEquiv.apply_symm_apply g x
    rw [hgx, h2 x hx, ← pow_mul, ← pow_add, add_comm] at ha
    exact ha.symm
  have h0 : d₁ + d₂ = 0 := by
    by_contra hne
    obtain ⟨x, hx, hxn⟩ := exists_const_ne_pow p F (Nat.pos_of_ne_zero hne)
    exact hxn (h12 x hx)
  omega

def weilDegFun (g : weilSubgroup p F) : ℤ :=
  if h : ∃ d : ℕ, ∀ x, isConst p x → g.val x = x ^ (p ^ d) then
    (h.choose : ℤ)
  else
    -((g.property.choose : ℤ))

lemma weilDegFun_pos {g : weilSubgroup p F} {d : ℕ}
    (h : ∀ x, isConst p x → g.val x = x ^ (p ^ d)) :
    weilDegFun p F g = (d : ℤ) := by
  have hex : ∃ d : ℕ, ∀ x, isConst p x → g.val x = x ^ (p ^ d) := ⟨d, h⟩
  simp only [weilDegFun, dite_eq_left, hex]
  exact_mod_cast weil_deg_unique p F hex.choose_spec h

lemma weilDegFun_neg {g : weilSubgroup p F} {d : ℕ}
    (h : ∀ x, isConst p x → g.val⁻¹ x = x ^ (p ^ d)) :
    weilDegFun p F g = -(d : ℤ) := by
  by_cases hex : ∃ d' : ℕ, ∀ x, isConst p x → g.val x = x ^ (p ^ d')
  · rcases hex with ⟨d', hd'⟩
    obtain ⟨rfl, rfl⟩ := weil_deg_sign_excl p F hd' h
    simpa using weilDegFun_pos p F hd'
  · simp only [weilDegFun, hex, ↓reduceDIte]
    rcases g.property.choose_spec with hpos | hneg
    · exact (hex ⟨_, hpos⟩).elim
    · congr 1
      exact_mod_cast weil_deg_unique p F hneg h

def weilDegHom : weilSubgroup p F →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (weilDegFun p F g)
  map_one' := by
    change Multiplicative.ofAdd (weilDegFun p F 1) = 1
    rw [weilDegFun_pos p F (d := 0) (fun x _ => by simp)]
    rfl
  map_mul' a b := by
    have : CharP (AlgebraicClosure F) p := charP_B p F
    apply Multiplicative.toAdd.injective
    change weilDegFun p F (a * b) = weilDegFun p F a + weilDegFun p F b
    rcases a.property with ⟨d₁, h₁ | h₁⟩ <;> rcases b.property with ⟨d₂, h₂ | h₂⟩
    · rw [weilDegFun_pos p F h₁, weilDegFun_pos p F h₂]
      have hmul : ∀ x, isConst p x → (a * b).val x = x ^ (p ^ (d₁ + d₂)) := fun x hx => by
        change a.val (b.val x) = _
        rw [h₂ x hx, h₁ _ (isConst_pow hx _), ← pow_mul, ← pow_add, add_comm]
      rw [weilDegFun_pos p F hmul]; push_cast; ring
    · rw [weilDegFun_pos p F h₁, weilDegFun_neg p F h₂]
      by_cases hle : d₂ ≤ d₁
      · have hmul : ∀ x, isConst p x → (a * b).val x = x ^ (p ^ (d₁ - d₂)) := fun x hx => by
          have hb_eq : x = (b.val x) ^ (p ^ d₂) := by simpa using h₂ (b.val x) (isConst_map b.val hx)
          change a.val (b.val x) = _
          rw [h₁ _ (isConst_map b.val hx)]
          conv_rhs => rw [hb_eq]
          rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
        rw [weilDegFun_pos p F hmul]; omega
      · have hlt : d₁ < d₂ := Nat.lt_of_not_ge hle
        have hmul : ∀ x, isConst p x → (a * b).val⁻¹ x = x ^ (p ^ (d₂ - d₁)) := fun x hx => by
          have h1' : (a.val * b.val)⁻¹ x = b.val⁻¹ (a.val⁻¹ x) := by rw [mul_inv_rev]; rfl
          change (a.val * b.val)⁻¹ x = _
          rw [h1', h₂ _ (isConst_map a.val⁻¹ hx)]
          have hx_eq : x = (a.val⁻¹ x) ^ (p ^ d₁) := by simpa using h₁ _ (isConst_map a.val⁻¹ hx)
          conv_rhs => rw [hx_eq]
          rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hlt.le]
        rw [weilDegFun_neg p F hmul]; omega
    · rw [weilDegFun_neg p F h₁, weilDegFun_pos p F h₂]
      by_cases hle : d₁ ≤ d₂
      · have hmul : ∀ x, isConst p x → (a * b).val x = x ^ (p ^ (d₂ - d₁)) := fun x hx => by
          change a.val (b.val x) = _
          rw [h₂ x hx]
          apply frob_pow_inj p d₁
          dsimp only
          have heq : x ^ (p ^ d₂) = (a.val (x ^ (p ^ d₂))) ^ (p ^ d₁) := by
            simpa using h₁ (a.val (x ^ (p ^ d₂))) (isConst_map a.val (isConst_pow hx _))
          rw [← heq, ← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
        rw [weilDegFun_pos p F hmul]; omega
      · have hlt : d₂ < d₁ := Nat.lt_of_not_ge hle
        have hmul : ∀ x, isConst p x → (a * b).val⁻¹ x = x ^ (p ^ (d₁ - d₂)) := fun x hx => by
          have h1' : (a.val * b.val)⁻¹ x = b.val⁻¹ (a.val⁻¹ x) := by rw [mul_inv_rev]; rfl
          change (a.val * b.val)⁻¹ x = _
          rw [h1']
          apply frob_pow_inj p d₂
          dsimp only
          have heq : a.val⁻¹ x = (b.val⁻¹ (a.val⁻¹ x)) ^ (p ^ d₂) := by
            simpa using h₂ _ (isConst_map b.val⁻¹ (isConst_map a.val⁻¹ hx))
          rw [← heq, h₁ x hx, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
        rw [weilDegFun_neg p F hmul]; omega
    · rw [weilDegFun_neg p F h₁, weilDegFun_neg p F h₂]
      have hmul : ∀ x, isConst p x → (a * b).val⁻¹ x = x ^ (p ^ (d₁ + d₂)) := fun x hx => by
        have h1' : (a.val * b.val)⁻¹ x = b.val⁻¹ (a.val⁻¹ x) := by rw [mul_inv_rev]; rfl
        change (a.val * b.val)⁻¹ x = _
        rw [h1', h₁ x hx, h₂ _ (isConst_pow hx _), ← pow_mul, ← pow_add, add_comm]
      rw [weilDegFun_neg p F hmul]; push_cast; ring

lemma weilDegHom_ker :
    (weilDegHom p F).ker = (gmSubgroup p F).subgroupOf (weilSubgroup p F) := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hg
    have h0 : weilDegFun p F g = 0 := congrArg Multiplicative.toAdd hg
    rcases g.property with ⟨d, h | h⟩
    · rw [weilDegFun_pos p F h] at h0
      have hd : d = 0 := by omega
      subst hd
      intro x hx; simpa using h x hx
    · rw [weilDegFun_neg p F h] at h0
      have hd : d = 0 := by omega
      subst hd
      intro x hx
      have hinv := h x hx
      simp only [pow_zero, pow_one] at hinv
      exact ((AlgEquiv.symm_apply_eq g.val).mp hinv).symm
  · intro hg
    apply Multiplicative.toAdd.injective
    change weilDegFun p F g = 0
    exact weilDegFun_pos p F (d := 0) (fun x hx => by simpa using hg x hx)

lemma exists_weil_gen :
    ∃ S : Finset (weilSubgroup p F),
      Subgroup.closure ((((gmSubgroup p F).subgroupOf (weilSubgroup p F) :
        Subgroup (weilSubgroup p F)) : Set (weilSubgroup p F)) ∪ (S : Set (weilSubgroup p F))) = ⊤ := by
  let R : AddSubgroup ℤ :=
    AddSubgroup.mk
      (AddSubmonoid.mk
        (AddSubsemigroup.mk (Set.range (weilDegFun p F))
          (by
            rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
            exact ⟨a * b, by
              have hm := congrArg Multiplicative.toAdd (map_mul (weilDegHom p F) a b)
              simpa [weilDegHom] using hm⟩))
        ⟨1, by
          have h1 : weilDegHom p F 1 = 1 := map_one _
          exact congrArg Multiplicative.toAdd h1⟩)
      (by
        rintro _ ⟨a, rfl⟩
        exact ⟨a⁻¹, by
          have hi := congrArg Multiplicative.toAdd (map_inv (weilDegHom p F) a)
          simpa [weilDegHom] using hi⟩)
  have : IsAddCyclic R := AddSubgroup.isAddCyclic R
  obtain ⟨⟨m, ⟨φ, hφ⟩⟩, hm⟩ := IsAddCyclic.exists_generator (α := R)
  refine ⟨{φ}, eq_top_iff.mpr fun g _ => ?_⟩
  obtain ⟨k, hk⟩ := hm ⟨weilDegFun p F g, ⟨g, rfl⟩⟩
  have hk' : k * m = weilDegFun p F g := by
    have hval := congrArg Subtype.val hk
    simpa [zsmul_eq_mul] using hval
  have hker : g * φ ^ (-k) ∈ (gmSubgroup p F).subgroupOf (weilSubgroup p F) := by
    rw [← weilDegHom_ker p F, MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    have hm1 : (weilDegHom p F (g * φ ^ (-k))).toAdd =
        weilDegFun p F g + (-k) * weilDegFun p F φ := by
      rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, zsmul_eq_mul]
      rfl
    rw [hm1, hφ, ← hk', toAdd_one]; ring
  have h1 : g * φ ^ (-k) ∈ Subgroup.closure ((((gmSubgroup p F).subgroupOf (weilSubgroup p F) :
      Subgroup (weilSubgroup p F)) : Set (weilSubgroup p F)) ∪ ({φ} : Finset (weilSubgroup p F))) :=
    Subgroup.subset_closure (Or.inl hker)
  have h2 : φ ^ k ∈ Subgroup.closure ((((gmSubgroup p F).subgroupOf (weilSubgroup p F) :
      Subgroup (weilSubgroup p F)) : Set (weilSubgroup p F)) ∪ ({φ} : Finset (weilSubgroup p F))) :=
    Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr (Finset.mem_singleton_self φ))) k
  have hprod := Subgroup.mul_mem _ h1 h2
  simpa [mul_assoc, zpow_neg] using hprod

end WeilSubgroup

section PipelineHelpers

lemma pmMat_continuous {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {k : Type} [Field k] [TopologicalSpace k] {n : ℕ}
    (τ : Γ →* Equiv.Perm (Fin n)) (hτ_open : IsOpen (τ.ker : Set Γ)) (i j : Fin n) :
    Continuous (fun g : Γ => pmMat (k := k) τ g i j) := by
  rw [continuous_iff_continuousAt]
  intro g
  let U : Set Γ := (fun x : Γ => g⁻¹ * x) ⁻¹' (τ.ker : Set Γ)
  have hU_open : IsOpen U := hτ_open.preimage (continuous_const.mul continuous_id)
  have hg_mem : g ∈ U := by
    change g⁻¹ * g ∈ τ.ker
    rw [inv_mul_cancel]
    exact τ.ker.one_mem
  have heq : (fun x : Γ => pmMat (k := k) τ x i j) =ᶠ[nhds g]
      (fun _ => pmMat (k := k) τ g i j) := by
    refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hg_mem) fun x hx => ?_
    have hker : τ (g⁻¹ * x) = 1 := hx
    have hτeq : τ x = τ g := by
      rw [map_mul, map_inv] at hker
      calc τ x = τ g * ((τ g)⁻¹ * τ x) := by group
        _ = τ g * 1 := by rw [hker]
        _ = τ g := mul_one _
    simp [pmMat, hτeq]
  exact continuousAt_const.congr heq.symm

lemma reg_left_mul_central {Γ : Type} [Group Γ] {k : Type} [Field k] {n : ℕ}
    (L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ) (τ : Γ →* Equiv.Perm (Fin n))
    (g : Γ) (c : L) (hc : ∀ x : L, c * x = x * c)
    (f : (Fin 1 → L) → k)
    (hf :
      (∃ p : MvPolynomial (Fin 1 × (Bool × Fin n × Fin n)) k,
        ∀ x : Fin 1 → L, f x = MvPolynomial.eval
          (fun a => if a.2.1 then (x a.1).val.val a.2.2.1 a.2.2.2
                    else (x a.1).val.inv a.2.2.1 a.2.2.2) p) ∧
      ∀ (a : L) (x b : Fin 1 → L),
        (∀ i, (b i).val.val = a.val.val * (x i).val.val * actMat τ g a.val.inv) →
          f b = f x) :
    (∃ p : MvPolynomial (Fin 1 × (Bool × Fin n × Fin n)) k,
      ∀ x : Fin 1 → L, f (fun _ => c * x 0) = MvPolynomial.eval
        (fun a => if a.2.1 then (x a.1).val.val a.2.2.1 a.2.2.2
                  else (x a.1).val.inv a.2.2.1 a.2.2.2) p) ∧
    ∀ (a : L) (x b : Fin 1 → L),
      (∀ i, (b i).val.val = a.val.val * (x i).val.val * actMat τ g a.val.inv) →
        f (fun _ => c * b 0) = f (fun _ => c * x 0) := by
  rcases hf with ⟨⟨p, hp⟩, hinv⟩
  constructor
  · let φ : Fin 1 × (Bool × Fin n × Fin n) → MvPolynomial (Fin 1 × (Bool × Fin n × Fin n)) k :=
      fun a =>
        if a.2.1 then
          ∑ s : Fin n, MvPolynomial.C (c.val.val a.2.2.1 s) * MvPolynomial.X (0, true, s, a.2.2.2)
        else
          ∑ s : Fin n, MvPolynomial.X (0, false, a.2.2.1, s) * MvPolynomial.C (c.val.inv s a.2.2.2)
    refine ⟨MvPolynomial.bind₁ φ p, fun x => ?_⟩
    rw [hp (fun _ => c * x 0)]
    let v : Fin 1 × (Bool × Fin n × Fin n) → k := fun a =>
      if a.2.1 then (x a.1).val.val a.2.2.1 a.2.2.2 else (x a.1).val.inv a.2.2.1 a.2.2.2
    have hev : ∀ (q : MvPolynomial (Fin 1 × (Bool × Fin n × Fin n)) k),
        MvPolynomial.eval v (MvPolynomial.bind₁ φ q) =
        MvPolynomial.eval (fun a => MvPolynomial.eval v (φ a)) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p₁ a ih => simp [map_mul, MvPolynomial.bind₁_X_right, ih]
    change MvPolynomial.eval _ p = MvPolynomial.eval v (MvPolynomial.bind₁ φ p)
    rw [hev]
    refine congrArg (fun w => MvPolynomial.eval w p) ?_
    funext ⟨idx, b, i, j⟩
    cases b
    · simp only [φ, v, Bool.false_eq_true, ↓reduceIte, map_sum, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C]
      change ((x 0).val.inv * c.val.inv) i j = _
      rw [Matrix.mul_apply]
    · simp only [φ, v, ↓reduceIte, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      change (c.val.val * (x 0).val.val) i j = _
      rw [Matrix.mul_apply]
  · intro a x b hab
    apply hinv a (fun _ => c * x 0) (fun _ => c * b 0)
    intro i
    have hca : c.val.val * a.val.val = a.val.val * c.val.val := by
      have h1 : (c * a).val.val = (a * c).val.val := congrArg (fun u : L => u.val.val) (hc a)
      exact h1
    change c.val.val * (b 0).val.val = a.val.val * (c.val.val * (x 0).val.val) * actMat τ g a.val.inv
    rw [hab 0, ← mul_assoc, ← mul_assoc, hca]
    simp only [mul_assoc]

private lemma continuousOn_sum_finset {X R ι : Type*} [TopologicalSpace X]
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]
    {s : Set X} (t : Finset ι) (f : ι → X → R) (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = (fun x => f a x + ∑ i ∈ t, f i x) := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end PipelineHelpers

/-- Main trace and Weil-parameter untwisting pipeline.
Transforms any `windows (fun v => shift v * z v)` datum into a `windows z` datum
given a central Weil 1-cocycle `η : GalF F → L` on `weilSet p F` that is trivial
on `gmSet p F` and locally twisted-conjugates `(η g)⁻¹ * T u (shift v * z v)`
to `T u (z v)` on `fr v`. -/
theorem trace_pipeline_untwist
    (p l n r : ℕ) [Fact p.Prime] [Fact l.Prime]
    (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k] [NormedAlgebra (Padic l) k]
    [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
    (u : Fin n → Fin r → ℤ)
    (L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ) (τ : GalF F →* Equiv.Perm (Fin n))
    (U : Type) (inertia fr : U → Set (GalF F))
    (z shift : U → Fin r → kˣ)
    (η : GalF F → L) :
    let ev := fun (t : Fin r → kˣ) (x : Fin r → ℤ) => ∏ i, t i ^ x i
    let T := fun (t : Fin r → kˣ) => Matrix.diagonal fun i => (ev t (u i)).val
    let cd := fun (a : (Matrix (Fin n) (Fin n) k)ˣ) (i : Bool × Fin n × Fin n) =>
      if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
    let act := fun (g : GalF F) (a : Matrix (Fin n) (Fin n) k) =>
      Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let pm := fun g : GalF F =>
      (Matrix.of fun i j => if i = τ g j then 1 else 0 : Matrix (Fin n) (Fin n) k)
    let reg := fun (m : ℕ) (y : Fin m → GalF F) (f : (Fin m → L) → k) =>
      (∃ p : MvPolynomial (Fin m × (Bool × Fin n × Fin n)) k,
        ∀ x : Fin m → L, f x = MvPolynomial.eval (fun a => cd (x a.1).val a.2) p) ∧
      ∀ (a : L) (x b : Fin m → L),
        (∀ i, (b i).val.val = a.val.val * (x i).val.val * act (y i) a.val.inv) → f b = f x
    let windows := fun (z₀ : U → Fin r → kˣ) =>
      ∃ (t : U → L) (tr : GalF F → k),
        (∀ v : U, (t v).val.val = T (z₀ v)) ∧
        (∀ a ∈ weilSet p F, ContinuousOn (fun x => tr (x * a)) (gmSet p F)) ∧
        (∀ v, ∀ g ∈ inertia v, ∀ a ∈ weilSet p F, tr (g * a) = tr a) ∧
        ∀ m, ∀ y : Fin m → GalF F, (∀ i, y i ∈ weilSet p F) →
          ∃ x : Fin m → L,
            (∀ w : List (Fin m), w.length ≤ n ^ 2 + 2 →
              Matrix.trace ((w.map (fun i => (x i).val.val * pm (y i))).prod) =
                tr ((w.map y).prod)) ∧
            ∀ i v, y i ∈ fr v → ∀ f, reg 1 (fun _ => y i) f →
              f (fun _ => x i) = f (fun _ => t v)
    0 < n →
    (∀ f h : MvPolynomial (Bool × Fin n × Fin n) k,
      (∀ x : L, MvPolynomial.eval (cd x.val) (f * h) = 0) →
      (∀ x : L, MvPolynomial.eval (cd x.val) f = 0) ∨
        (∀ x : L, MvPolynomial.eval (cd x.val) h = 0)) →
    (∀ x : (Matrix (Fin n) (Fin n) k)ˣ,
      (∀ f, (∀ y : L, MvPolynomial.eval (cd y.val) f = 0) → MvPolynomial.eval (cd x) f = 0) →
      x ∈ L) →
    (∀ N : Subgroup L, N.Normal → (∀ a ∈ N, (a.val.val - 1) ^ n = 0) → N = ⊥) →
    (∀ t : Fin r → kˣ, ∃ g ∈ L, g.val = T t) →
    (∀ g : GalF F, ∀ x : L, ∃ y : L, y.val.val = act g x.val.val) →
    IsOpen (τ.ker : Set (GalF F)) →
    (∀ v : U, fr v ⊆ weilSet p F) →
    (∀ v : U, inertia v ⊆ gmSet p F) →
    (∀ v : U, inertia v ⊆ (τ.ker : Set (GalF F))) →
    (∀ g ∈ weilSet p F, ∀ x : L, η g * x = x * η g) →
    (∀ g ∈ weilSet p F, ∀ a ∈ weilSet p F,
      (η (g * a)).val.val = (η g).val.val * act g (η a).val.val) →
    (∀ g ∈ gmSet p F, η g = 1) →
    (∀ v : U, ∀ g ∈ fr v, ∀ (t' t : L),
      t'.val.val = T (shift v * z v) → t.val.val = T (z v) →
      ∃ a : L, ((η g)⁻¹ * t').val.val = a.val.val * t.val.val * act g a.val.inv) →
    windows (fun v => shift v * z v) →
    windows z := by
  intro ev T cd act pm reg windows hn hL_irr hL_cl hL_red hL_tor hL_act hτ_open hfr_W hin_gm
    hin_ker hη_cent hη_coc hη_gm hη_match hwin
  rcases hwin with ⟨t', tr', ht', hcont', hinert', hwin'⟩
  -- Step 1: Apply V4WeilTraceCoefficientDescent to `tr'` on `weilSubgroup p F`.
  let W : Subgroup (GalF F) := weilSubgroup p F
  let H : Subgroup W := (gmSubgroup p F).subgroupOf W
  have : H.Normal := ⟨fun n hn g => by
    change (g * n * g⁻¹).val ∈ gmSubgroup p F
    exact (gm_normal p F).conj_mem n.val hn g.val⟩
  obtain ⟨Sgen, hSgen⟩ := exists_weil_gen p F
  have hcont_W : ∀ a : W, ContinuousOn (fun x : W => tr' (x * a).val) (H : Set W) := by
    intro a
    have hcomp : ContinuousOn ((fun x : GalF F => tr' (x * a.val)) ∘ Subtype.val) (H : Set W) :=
      (hcont' a.val a.property).comp continuous_subtype_val.continuousOn (fun x hx => hx)
    exact hcomp
  have hwin2 : ∀ m : ℕ, ∀ y : Fin m → W,
      ∃ A : Fin m → Matrix (Fin n) (Fin n) k,
        ∀ i j, Matrix.trace (A i * A j) = tr' (y i * y j).val := by
    intro m y
    obtain ⟨x, hx_tr, _⟩ := hwin' m (fun i => (y i).val) (fun i => (y i).property)
    refine ⟨fun i => (x i).val.val * pm (y i).val, fun i j => ?_⟩
    have h2 := hx_tr [i, j] (by simp)
    simpa [List.map_cons, List.prod_cons, List.prod_nil, mul_one] using h2
  obtain ⟨B, hB_fd, hB_mem⟩ :=
    Conjectures.LanglandsBridges.V4WeilTraceCoefficientDescent
      l n k W H Sgen (fun g : W => tr' g.val) (gm_isCompact p F) hSgen hcont_W hwin2
  -- Step 2: Apply V4FiniteTraceWindowCoherence.
  have hgm_W : gmSet p F ⊆ (W : Set (GalF F)) := gm_le_weil p F
  have hv_sub : ∀ v : U, fr v ⊆ (W : Set (GalF F)) ∧
      inertia v ⊆ (W : Set (GalF F)) ∧ inertia v ⊆ (τ.ker : Set (GalF F)) :=
    fun v => ⟨hfr_W v, Set.Subset.trans (hin_gm v) hgm_W, hin_ker v⟩
  have hB_mem' : ∀ g ∈ W, tr' g ∈ B := fun g hg => hB_mem ⟨g, hg⟩
  obtain ⟨E, hE_const, hE_alg, hE_sub, hE_word, hE_fr⟩ :=
    Conjectures.LanglandsBridges.V4FiniteTraceWindowCoherence
      (GalF F) U l n r k L τ W (gmSet p F) inertia fr u (fun v => shift v * z v) t' tr' B
      hn hL_irr hL_cl hL_red hL_act hτ_open hgm_W hv_sub ht' hB_fd hB_mem' hcont' hinert' hwin'
  -- Step 3: Apply V4BoundedExcursionWeilReconstruction.
  obtain ⟨ρ', hρ'_coc, hρ'_cont, _, _, hρ'_E, hρ'_inert, _, _⟩ :=
    Conjectures.LanglandsBridges.V4BoundedExcursionWeilReconstruction
      (GalF F) U l n r k L τ W (gmSet p F) inertia fr u (fun v => shift v * z v) t' tr' B
      hn hL_irr hL_cl hL_red hL_act hτ_open hgm_W hv_sub ht' hB_fd hB_mem' hcont' hinert'
      E hE_const hE_alg hE_sub hE_word hE_fr
  -- Step 4: Untwist `ρ'` by `η`: define `ρ g := (η g)⁻¹ * ρ' g`.
  let ρ : GalF F → L := fun g => (η g)⁻¹ * ρ' g
  let tr : GalF F → k := fun g => Matrix.trace ((ρ g).val.val * pm g)
  have hη_inv_cent : ∀ g ∈ weilSet p F, ∀ x : L, (η g)⁻¹ * x = x * (η g)⁻¹ := by
    intro g hg x
    have h1 := hη_cent g hg x
    calc (η g)⁻¹ * x = (η g)⁻¹ * (x * η g) * (η g)⁻¹ := by group
      _ = (η g)⁻¹ * (η g * x) * (η g)⁻¹ := by rw [← h1]
      _ = x * (η g)⁻¹ := by group
  -- Cocycle law for `ρ` on `weilSet p F`.
  have hρ_coc : ∀ g ∈ weilSet p F, ∀ a ∈ weilSet p F,
      (ρ (g * a)).val.val = (ρ g).val.val * act g (ρ a).val.val := by
    intro g hg a ha
    have hga : g * a ∈ weilSet p F := W.mul_mem hg ha
    let c : L := (η (g * a))⁻¹ * η g
    have hc_cent : ∀ x : L, c * x = x * c := by
      intro x
      dsimp only [c]
      rw [mul_assoc, hη_cent g hg x, ← mul_assoc, hη_inv_cent (g * a) hga x, mul_assoc]
    have hc_eq : c.val.val = act g ((η a)⁻¹).val.val := by
      have h1 : (η (g * a)).val.val * act g ((η a)⁻¹).val.val = (η g).val.val := by
        rw [hη_coc g hg a ha, mul_assoc]
        have hact : act g (η a).val.val * act g ((η a)⁻¹).val.val = 1 := by
          change actMat τ g (η a).val.val * actMat τ g (η a).val.inv = 1
          rw [← actMat_mul, (η a).val.val_inv, actMat_one]
        rw [hact, mul_one]
      have h2 := congrArg (fun M => ((η (g * a))⁻¹).val.val * M) h1
      have hinvL : ((η (g * a))⁻¹).val.val * (η (g * a)).val.val = 1 := (η (g * a)).val.inv_val
      rw [← mul_assoc, hinvL, one_mul] at h2
      exact h2.symm
    have hη_ga_eq : (η (g * a))⁻¹ = (η g)⁻¹ * c := by
      dsimp only [c]
      calc (η (g * a))⁻¹ = ((η (g * a))⁻¹ * η g) * (η g)⁻¹ := by group
        _ = (η g)⁻¹ * ((η (g * a))⁻¹ * η g) := (hη_inv_cent g hg _).symm
    have hmul_c : (c * ρ' g).val.val = (ρ' g * c).val.val :=
      congrArg (fun u : L => u.val.val) (hc_cent (ρ' g))
    calc (ρ (g * a)).val.val
        = ((η (g * a))⁻¹).val.val * (ρ' (g * a)).val.val := rfl
      _ = ((η g)⁻¹ * c).val.val * ((ρ' g).val.val * act g (ρ' a).val.val) := by
            rw [hη_ga_eq, hρ'_coc g hg a ha]
      _ = ((η g)⁻¹).val.val * (c.val.val * (ρ' g).val.val) * act g (ρ' a).val.val := by
            change (((η g)⁻¹).val.val * c.val.val) * _ = _
            simp only [mul_assoc]
      _ = ((η g)⁻¹).val.val * ((ρ' g).val.val * c.val.val) * act g (ρ' a).val.val := by
            rw [show c.val.val * (ρ' g).val.val = (ρ' g).val.val * c.val.val from hmul_c]
      _ = (ρ g).val.val * (act g ((η a)⁻¹).val.val * act g (ρ' a).val.val) := by
            rw [hc_eq]
            change (((η g)⁻¹).val.val * _) * _ = (((η g)⁻¹).val.val * _) * _
            simp only [mul_assoc]
      _ = (ρ g).val.val * act g (ρ a).val.val := by
            change (ρ g).val.val * (actMat τ g ((η a)⁻¹).val.val * actMat τ g (ρ' a).val.val) =
              (ρ g).val.val * actMat τ g (((η a)⁻¹).val.val * (ρ' a).val.val)
            rw [actMat_mul]
  have hρ_one : (ρ 1).val.val = 1 := by
    have h1 := hρ_coc 1 W.one_mem 1 W.one_mem
    rw [mul_one] at h1
    have hact1 : act 1 (ρ 1).val.val = (ρ 1).val.val := actMat_one_g τ _
    rw [hact1] at h1
    have h2 := congrArg (fun M => (ρ 1).val.inv * M) h1
    rw [← mul_assoc, (ρ 1).val.inv_val, one_mul] at h2
    exact h2.symm
  -- Choose `t : U → L` with `(t v).val.val = T (z v)`.
  choose t_raw ht_mem ht_eq using fun v : U => hL_tor (z v)
  let t : U → L := fun v => ⟨t_raw v, ht_mem v⟩
  have ht : ∀ v : U, (t v).val.val = T (z v) := ht_eq
  refine ⟨t, tr, ht, ?_, ?_, ?_⟩
  -- Condition (B): continuity of `x ↦ tr (x * a)` on `gmSet p F`.
  · intro a ha
    let M₀ : Matrix (Fin n) (Fin n) k := (ρ a).val.val * pm a
    have hfun_eq : ∀ x ∈ gmSet p F,
        tr (x * a) = ∑ i : Fin n, ∑ s : Fin n,
          (∑ q : Fin n, (ρ' x).val.val i q * pm x q s) * M₀ s i := by
      intro x hx
      have hxW : x ∈ weilSet p F := hgm_W hx
      have hρx : ρ x = ρ' x := by
        dsimp only [ρ]
        rw [hη_gm x hx, inv_one, one_mul]
      have hprod : (ρ (x * a)).val.val * pm (x * a) = (ρ' x).val.val * pm x * M₀ := by
        rw [hρ_coc x hxW a ha, hρx]
        change (ρ' x).val.val * actMat τ x (ρ a).val.val * pmMat τ (x * a) =
          (ρ' x).val.val * pmMat τ x * ((ρ a).val.val * pmMat τ a)
        rw [pmMat_mul, ← mul_assoc, mul_assoc (ρ' x).val.val, actMat_mul_pm]
        simp only [mul_assoc]
      dsimp only [tr]
      rw [hprod]
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_apply]
    have hsum_cont : ContinuousOn
        (fun x : GalF F => ∑ i : Fin n, ∑ s : Fin n,
          (∑ q : Fin n, (ρ' x).val.val i q * pm x q s) * M₀ s i) (gmSet p F) := by
      refine continuousOn_sum_finset _ _ fun i _ => continuousOn_sum_finset _ _ fun s _ => ?_
      refine ContinuousOn.mul ?_ continuousOn_const
      refine continuousOn_sum_finset _ _ fun q _ => ?_
      exact (hρ'_cont i q).mul (pmMat_continuous τ hτ_open q s).continuousOn
    exact hsum_cont.congr hfun_eq
  -- Condition (C): invariance under `inertia v`.
  · intro v g hg a ha
    have hg_gm : g ∈ gmSet p F := hin_gm v hg
    have hg_W : g ∈ weilSet p F := hgm_W hg_gm
    have hτg : τ g = 1 := hin_ker v hg
    have hτg_inv : τ g⁻¹ = 1 := by rw [map_inv, hτg, inv_one]
    have hρg : ρ g = 1 := by
      dsimp only [ρ]
      rw [hη_gm g hg_gm, hρ'_inert v g hg, inv_one, one_mul]
    have hact_id : act g (ρ a).val.val = (ρ a).val.val := by
      ext i j
      dsimp only [act]
      rw [Matrix.of_apply, hτg_inv]
      rfl
    have hpm_id : pm g = 1 := by
      ext i j; simp [pm, hτg, Matrix.one_apply]
    have hprod : (ρ (g * a)).val.val * pm (g * a) = (ρ a).val.val * pm a := by
      rw [hρ_coc g hg_W a ha, hρg, hact_id]
      change 1 * (ρ a).val.val * pmMat τ (g * a) = (ρ a).val.val * pmMat τ a
      rw [one_mul, pmMat_mul]
      change (ρ a).val.val * (pm g * pm a) = (ρ a).val.val * pm a
      rw [hpm_id, one_mul]
    dsimp only [tr]
    rw [hprod]
  -- Condition (D): finite trace windows + Frobenius local matching.
  · intro m y hy
    refine ⟨fun i => ρ (y i), ?_, ?_⟩
    · intro w hw
      clear hw
      have hword : (w.map (fun i => (ρ (y i)).val.val * pm (y i))).prod =
          (ρ ((w.map y).prod)).val.val * pm ((w.map y).prod) ∧
          (w.map y).prod ∈ weilSet p F := by
        induction w with
        | nil =>
          refine ⟨?_, W.one_mem⟩
          simp only [List.map_nil, List.prod_nil, hρ_one, one_mul]
          exact (pmMat_one τ).symm
        | cons i ws ih =>
          rcases ih with ⟨ih_eq, ih_mem⟩
          refine ⟨?_, W.mul_mem (hy i) ih_mem⟩
          simp only [List.map_cons, List.prod_cons]
          rw [ih_eq]
          change ((ρ (y i)).val.val * pmMat τ (y i)) *
              ((ρ ((ws.map y).prod)).val.val * pmMat τ ((ws.map y).prod)) =
            (ρ (y i * (ws.map y).prod)).val.val * pmMat τ (y i * (ws.map y).prod)
          rw [hρ_coc (y i) (hy i) ((ws.map y).prod) ih_mem, pmMat_mul]
          calc ((ρ (y i)).val.val * pmMat τ (y i)) *
                  ((ρ ((ws.map y).prod)).val.val * pmMat τ ((ws.map y).prod))
              = (ρ (y i)).val.val * (pmMat τ (y i) * (ρ ((ws.map y).prod)).val.val) *
                  pmMat τ ((ws.map y).prod) := by simp only [mul_assoc]
            _ = (ρ (y i)).val.val * (actMat τ (y i) (ρ ((ws.map y).prod)).val.val *
                  pmMat τ (y i)) * pmMat τ ((ws.map y).prod) := by rw [← actMat_mul_pm]
            _ = (ρ (y i)).val.val * act (y i) (ρ ((ws.map y).prod)).val.val *
                  (pmMat τ (y i) * pmMat τ ((ws.map y).prod)) := by simp only [act, actMat, mul_assoc]
      dsimp only [tr]
      rw [hword.1]
    · intro i v hfr f hf
      have hgW : y i ∈ weilSet p F := hfr_W v hfr
      let f' : (Fin 1 → L) → k := fun x => f (fun _ => (η (y i))⁻¹ * x 0)
      have hf' : reg 1 (fun _ => y i) f' :=
        reg_left_mul_central L τ (y i) ((η (y i))⁻¹) (hη_inv_cent (y i) hgW) f hf
      have hsmall1 : 1 ≤ n ^ 2 + 2 ∧ ∀ _ : Fin 1, y i ∈ W := ⟨by omega, fun _ => hgW⟩
      have hE_eq1 : E 1 (fun _ => y i) f' = f' (fun _ => ρ' (y i)) :=
        hρ'_E 1 (fun _ => y i) hsmall1 (by omega) f' hf'
      have hE_eq2 : E 1 (fun _ => y i) f' = f' (fun _ => t' v) :=
        hE_fr v (y i) hfr f' hf'
      have hmatch : f (fun _ => ρ (y i)) = f (fun _ => (η (y i))⁻¹ * t' v) :=
        hE_eq1.symm.trans hE_eq2
      obtain ⟨a, ha⟩ := hη_match v (y i) hfr (t' v) (t v) (ht' v) (ht v)
      have hconj : f (fun _ => (η (y i))⁻¹ * t' v) = f (fun _ => t v) :=
        hf.2 a (fun _ => t v) (fun _ => (η (y i))⁻¹ * t' v) (fun _ => ha)
      exact hmatch.trans hconj

end
end V4WTDU
