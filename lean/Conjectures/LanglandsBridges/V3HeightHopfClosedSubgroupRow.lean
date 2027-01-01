import Conjectures.LanglandsBridges.BridgeV1IntegralCoalgebraMatrixGenerators
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.LinearAlgebra.Matrix.CauchyBinet
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.EquivFin

private theorem hopfBasisAux {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) :
    ∃ (m : ℕ) (w : Module.Basis (Fin m) K V),
      ∀ x ∈ U, x ∈ Submodule.span K (w '' {i | w i ∈ U}) := by
  classical
  have : Module.Free K U := Module.Free.of_divisionRing K U
  let v := Module.finBasis K U
  let d : Fin (Module.finrank K U) → V := fun i => (v i).val
  have hd : LinearIndependent K d :=
    v.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  let e := Module.Basis.extend hd.linearIndepOn_id
  let m := Module.finrank K V
  let w : Module.Basis (Fin m) K V := e.reindex (e.indexEquiv (Module.finBasis K V))
  have sub : Set.range d ⊆ Set.range w := by
    unfold w e
    rw [Module.Basis.range_reindex, Module.Basis.range_extend]
    exact hd.linearIndepOn_id.subset_extend _
  refine ⟨m, w, ?_⟩
  intro x hx
  have h := congrArg U.subtype (v.sum_repr (⟨x, hx⟩ : U))
  simp only [map_sum, map_smul] at h
  change (∑ i, (v.repr (⟨x, hx⟩ : U)) i • d i) = x at h
  rw [← h]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  obtain ⟨j, hj⟩ := sub (Set.mem_range_self i)
  refine ⟨j, ?_, hj⟩
  change w j ∈ U
  rw [hj]
  exact (v i).property

theorem hopfAdapt (K A : Type) [Field K] [CommRing A] [HopfAlgebra K A]
    [Algebra.FiniteType K A] (I : Ideal A) [I.IsHopfIdeal K] (S : Finset A) :
    ∃ (m : ℕ) (b : Fin m → A) (c : Fin m × Fin m → A),
      LinearIndependent K b ∧ (∀ a ∈ S, a ∈ Submodule.span K (Set.range b)) ∧
      (∀ j, Coalgebra.comul (R := K) (b j) = ∑ i, TensorProduct.tmul K (b i) (c (i,j))) ∧
      (∀ a ∈ I, a ∈ Submodule.span K (Set.range b) →
        a ∈ Submodule.span K (b '' {j | b j ∈ I})) := by
  classical
  obtain ⟨V, hV, hS, hst⟩ := stable258 K S
  let : Module.Finite K V := Module.Finite.iff_fg.mpr hV
  -- Extend a basis of the inverse image of I under V ↪ A.
  let U : Submodule K V := (Submodule.restrictScalars K I).comap V.subtype
  obtain ⟨m, w, hw⟩ := hopfBasisAux U
  let b : Fin m → A := fun i => (w i).val
  have hb : LinearIndependent K b :=
    w.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hv : V ≤ Submodule.span K (Set.range b) := by
    intro a ha
    have h := congrArg V.subtype (w.sum_repr (⟨a, ha⟩ : V))
    simp only [map_sum, map_smul] at h
    change (∑ i, (w.repr (⟨a, ha⟩ : V)) i • b i) = a at h
    rw [← h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hv' : Submodule.span K (Set.range b) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (w i).property
  have repr (z : TensorProduct K V A) : ∃ f : Fin m → A,
      TensorProduct.map V.subtype (LinearMap.id : A →ₗ[K] A) z =
        ∑ i, TensorProduct.tmul K (b i) (f i) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨fun i => (w.repr x) i • y, ?_⟩
      conv_lhs => rw [← w.sum_repr x]
      simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.map_tmul, map_smul,
        LinearMap.id_apply, TensorProduct.smul_tmul, TensorProduct.tmul_smul, b,
        Submodule.subtype_apply]
    | add x y hx hy =>
      obtain ⟨f, hf⟩ := hx
      obtain ⟨g, hg⟩ := hy
      refine ⟨fun i => f i + g i, ?_⟩
      rw [map_add, hf, hg]
      simp [TensorProduct.tmul_add, Finset.sum_add_distrib]
  have ex (j : Fin m) : ∃ f : Fin m → A,
      Coalgebra.comul (R := K) (b j) = ∑ i, TensorProduct.tmul K (b i) (f i) := by
    obtain ⟨z, hz⟩ := hst _ (w j).property
    obtain ⟨f, hf⟩ := repr z
    exact ⟨f, hz.symm.trans hf⟩
  choose f hf using ex
  refine ⟨m, b, fun ij => f ij.2 ij.1, hb, fun a ha => hv (hS a ha), hf, ?_⟩
  intro a ha hspan
  let L := Submodule.span K (b '' {j | b j ∈ I})
  have inc : Submodule.span K (w '' {i | w i ∈ U}) ≤ L.comap V.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change b j ∈ L
    exact Submodule.subset_span ⟨j, hj, rfl⟩
  exact inc (hw ⟨a, hv' hspan⟩ ha)

theorem hopfEntry {K A : Type} [Field K] [CommRing A] [HopfAlgebra K A]
    (I : Ideal A) [I.IsHopfIdeal K] {m : ℕ} {b : Fin m → A} (c : Fin m × Fin m → A)
    (hb : LinearIndependent K b)
    (hm : ∀ j, Coalgebra.comul (R := K) (b j) = ∑ i, TensorProduct.tmul K (b i) (c (i,j)))
    (ha : ∀ a ∈ I, a ∈ Submodule.span K (Set.range b) →
      a ∈ Submodule.span K (b '' {j | b j ∈ I}))
    (i j : Fin m) (hi : b i ∉ I) (hj : b j ∈ I) : c (i,j) ∈ I := by
  classical
  let π := (Ideal.Quotient.mkₐ K I).toLinearMap
  let V := Submodule.span K (b '' {i}ᶜ)
  have hl : V ≤ Submodule.span K (Set.range b) :=
    Submodule.span_mono (Set.image_subset_range _ _)
  have hne : π (b i) ∉ V.map π := by
    rintro ⟨x,hx,he⟩
    have hd : b i - x ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change π (b i - x) = 0
      rw [map_sub,he,sub_self]
    have hs := ha _ hd (Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i)) (hl hx))
    have ht : Submodule.span K (b '' {j | b j ∈ I}) ≤ V := by
      apply Submodule.span_mono
      apply Set.image_mono
      intro l h
      exact fun he => hi ((show l = i from he) ▸ (show b l ∈ I from h))
    exact hb.notMem_span i (by simpa using V.add_mem (ht hs) hx)
  obtain ⟨f,hf,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  have hv (l : Fin m) (hl' : l ≠ i) : f (π (b l)) = 0 := by
    change f (π (b l)) ∈ (⊥ : Submodule K K)
    rw [← hzero]
    exact ⟨π (b l), ⟨b l, Submodule.subset_span ⟨l,hl',rfl⟩,rfl⟩,rfl⟩
  have eq := Bialgebra.Quotient.comul_mk (R := K) I (b j)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero, hm] at eq
  have H := congrArg (fun z => TensorProduct.lid K (A ⧸ I) (f.rTensor (A ⧸ I) z)) eq
  simp only [map_zero, map_sum, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul] at H
  change (0 : A ⧸ I) = ∑ l, f (π (b l)) • π (c (l,j)) at H
  rw [Finset.sum_eq_single i (fun l _ ne => by rw [hv l ne, zero_smul])
    (by simp)] at H
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((smul_eq_zero.mp H.symm).resolve_left hf)

open scoped Classical in
theorem hopfGrow {K A : Type} [Field K] [CommRing A] [HopfAlgebra K A]
    [Algebra.FiniteType K A] (I : Ideal A) [I.IsHopfIdeal K]
    {U S : Finset A} (hU : Algebra.adjoin K (↑U : Set A) = ⊤)
    (hS : Ideal.span (↑S : Set A) = I)
    {m : ℕ} {b : Fin m → A} (c : Fin m × Fin m → A)
    (hb : LinearIndependent K b)
    (hV : ∀ a ∈ S ∪ U, a ∈ Submodule.span K (Set.range b))
    (hm : ∀ j, Coalgebra.comul (R := K) (b j) = ∑ i, TensorProduct.tmul K (b i) (c (i,j)))
    (ha : ∀ a ∈ I, a ∈ Submodule.span K (Set.range b) →
      a ∈ Submodule.span K (b '' {j | b j ∈ I})) :
    Algebra.adjoin K (Set.range c) = ⊤ ∧
      Ideal.span {a : A | ∃ i j, b i ∉ I ∧ b j ∈ I ∧ c (i,j) = a} = I := by
  classical
  have hex (j : Fin m) : b j = ∑ i, Coalgebra.counit (R := K) (b i) • c (i,j) := by
    have h := Coalgebra.rTensor_counit_comul (R := K) (b j)
    rw [hm] at h
    have he := congrArg (TensorProduct.lid K A) h
    simp only [map_sum,LinearMap.rTensor_tmul,TensorProduct.lid_tmul,one_smul] at he
    exact he.symm
  constructor
  · let D := Algebra.adjoin K (Set.range c)
    have hsub : Submodule.span K (Set.range b) ≤ D.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rw [hex]
      exact D.sum_mem fun i _ => D.smul_mem (Algebra.subset_adjoin (Set.mem_range_self (i,j))) _
    apply top_unique
    have hu : Algebra.adjoin K (↑U : Set A) ≤ D := Algebra.adjoin_le fun x hx =>
      hsub (hV x (Finset.mem_union_right _ hx))
    rwa [hU] at hu
  · let J := Ideal.span {a : A | ∃ i j, b i ∉ I ∧ b j ∈ I ∧ c (i,j) = a}
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,j,hi,hj,rfl⟩
      exact hopfEntry I c hb hm ha i j hi hj
    · have hsub : Submodule.span K (b '' {j | b j ∈ I}) ≤ J.restrictScalars K := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        rw [hex]
        apply Submodule.sum_mem
        intro i _
        by_cases hi : b i ∈ I
        · have h0 : Coalgebra.counit (R := K) (b i) = 0 :=
            Submodule.IsCoideal.counit_eq_zero (I := I.restrictScalars K) hi
          rw [h0, zero_smul]
          exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (show c (i,j) ∈ J from
            Ideal.subset_span ⟨i,j,hi,hj,rfl⟩)
      have ht : Ideal.span (↑S : Set A) ≤ J := by
        apply Ideal.span_le.mpr
        intro x hx
        exact hsub (ha x (hS ▸ (show x ∈ Ideal.span (↑S : Set A) from Ideal.subset_span hx))
          (hV x (Finset.mem_union_left _ hx)))
      rwa [hS] at ht

lemma hopfUnit {K A : Type} [Field K] [CommRing A] [HopfAlgebra K A]
    {n : ℕ} (c : Matrix (Fin n) (Fin n) A)
    (hε : ∀ i j, Coalgebra.counit (R := K) (c i j) = if i = j then 1 else 0)
    (hΔ : ∀ i j, Coalgebra.comul (R := K) (c i j) =
      ∑ l, TensorProduct.tmul K (c i l) (c l j)) : IsUnit c := by
  let d := c.map (HopfAlgebra.antipode K)
  let r (i j : Fin n) : Coalgebra.Repr K (c i j) (Fin n) :=
    ⟨Finset.univ, fun l => c i l, fun l => c l j, (hΔ i j).symm⟩
  have he (i j : Fin n) : algebraMap K A (Coalgebra.counit (R := K) (c i j)) =
      (1 : Matrix (Fin n) (Fin n) A) i j := by
    rw [hε, Matrix.one_apply]
    split <;> simp
  refine ⟨⟨c, d, ?_, ?_⟩, rfl⟩
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    exact (HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (r i j)).trans (he i j)
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    exact (HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (r i j)).trans (he i j)

theorem hopfFinal {K A : Type} [Field K] [CommRing A] [HopfAlgebra K A]
    {I : Ideal A} {n : ℕ} {o : Fin n} {c : Matrix (Fin n) (Fin n) A}
    (hε : ∀ i j, Coalgebra.counit (R := K) (c i j) = if i = j then 1 else 0)
    (hΔ : ∀ i j, Coalgebra.comul (R := K) (c i j) =
      ∑ l, TensorProduct.tmul K (c i l) (c l j))
    (hgen : Algebra.adjoin K (Set.range (fun ij : Fin n × Fin n => c ij.1 ij.2)) = ⊤)
    (hspan : Ideal.span (c o '' {j | j ≠ o}) = I) :
    ∀ (B : Type) [CommRing B] [Algebra K B],
      ∃ ρ : WithConv (A →ₐ[K] B) →* Matrix (Fin n) (Fin n) B,
        Function.Injective ρ ∧
        (∀ (x : WithConv (A →ₐ[K] B)) i j, ρ x i j = x.ofConv (c i j)) ∧
        (∀ x : WithConv (A →ₐ[K] B), ((∀ a ∈ I, x.ofConv a = 0) ↔ (∀ j, j ≠ o → ρ x o j = 0))) ∧
        (∀ x : WithConv (A →ₐ[K] B), (∀ a ∈ I, x.ofConv a = 0) →
          IsUnit (ρ x o o) ∧ ∀ y j, ρ (x * y) o j = ρ x o o * ρ y o j) ∧
        ∀ (C : Type) [CommRing C] [Algebra K C] (f : B →ₐ[K] C) (x : WithConv (A →ₐ[K] B)),
          (ρ x).map f = c.map (f.comp x.ofConv) := by
  classical
  intro B _ _
  let ρ : WithConv (A →ₐ[K] B) →* Matrix (Fin n) (Fin n) B := {
    toFun := fun x => c.map x.ofConv
    map_one' := by
      apply Matrix.ext
      intro i j
      change (1 : WithConv (A →ₐ[K] B)) (c i j) = (1 : Matrix (Fin n) (Fin n) B) i j
      rw [AlgHom.convOne_apply, hε, Matrix.one_apply]
      split <;> simp
    map_mul' := by
      intro x y
      apply Matrix.ext
      intro i j
      change (x * y) (c i j) = (c.map x.ofConv * c.map y.ofConv) i j
      rw [AlgHom.convMul_apply, hΔ, map_sum, Matrix.mul_apply]
      simp only [Algebra.TensorProduct.lift_tmul, Matrix.map_apply]
  }
  have hrow (x : WithConv (A →ₐ[K] B)) :
      (∀ a ∈ I, x.ofConv a = 0) ↔ (∀ j, j ≠ o → ρ x o j = 0) := by
    constructor
    · intro hx j hj
      apply hx
      rw [← hspan]
      exact Ideal.subset_span ⟨j, hj, rfl⟩
    · intro hx a ha
      have hle : I ≤ RingHom.ker x.ofConv := by
        rw [← hspan, Ideal.span_le]
        rintro _ ⟨j, hj, rfl⟩
        exact RingHom.mem_ker.mpr (hx j hj)
      exact RingHom.mem_ker.mp (hle ha)
  refine ⟨ρ, ?_, fun _ _ _ => rfl, hrow, ?_, fun _ _ _ _ _ => rfl⟩
  · intro x y he
    apply WithConv.ofConv_injective
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) he
  · intro x hx
    have hm (y : WithConv (A →ₐ[K] B)) (j : Fin n) :
        ρ (x * y) o j = ρ x o o * ρ y o j := by
      rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single_of_mem o (Finset.mem_univ _)]
      intro l _ hl
      rw [(hrow x).mp hx l hl, zero_mul]
    refine ⟨?_, hm⟩
    obtain ⟨d, hd⟩ := hopfUnit c hε hΔ
    let D : Matrix (Fin n) (Fin n) A := d.inv
    have hinv : c * D = 1 := by rw [← hd]; exact d.val_inv
    have he : (∑ l, c o l * D l o) = 1 := by
      rw [← Matrix.mul_apply, hinv, Matrix.one_apply_eq]
    have hunit : ρ x o o * x.ofConv (D o o) = 1 := by
      have h := congrArg x.ofConv he
      rw [map_sum, map_one, Finset.sum_eq_single_of_mem o (Finset.mem_univ _)] at h
      · rw [map_mul] at h
        exact h
      · intro l _ hl
        rw [map_mul, show x.ofConv (c o l) = 0 from (hrow x).mp hx l hl, zero_mul]
    exact ⟨⟨ρ x o o, x.ofConv (D o o), hunit, (mul_comm _ _).trans hunit⟩, rfl⟩

theorem hopfMinorSpan {A : Type} [CommRing A] {m r : ℕ}
    (c : Matrix (Fin m) (Fin m) A) (hc : IsUnit c)
    (o : {U : Finset (Fin m) // U.card = r}) :
    let idx := fun T : {U : Finset (Fin m) // U.card = r} => T.val.orderEmbOfFin T.property
    Ideal.span ((fun j : {U : Finset (Fin m) // U.card = r} =>
      (c.submatrix (idx o) (idx j)).det) '' {j | j ≠ o}) =
    Ideal.span {a : A | ∃ i : Fin r, ∃ j : Fin m,
      j ∉ Set.range (idx o) ∧ c (idx o i) j = a} := by
  classical
  intro idx
  let P := Ideal.span ((fun j : {U : Finset (Fin m) // U.card = r} =>
    (c.submatrix (idx o) (idx j)).det) '' {j | j ≠ o})
  let Q := Ideal.span {a : A | ∃ i : Fin r, ∃ j : Fin m,
    j ∉ Set.range (idx o) ∧ c (idx o i) j = a}
  have hr (t : {U : Finset (Fin m) // U.card = r}) :
      Set.range (idx t) = (t.val : Set (Fin m)) :=
    Finset.range_orderEmbOfFin t.val t.property
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    have ex : ∃ i : Fin r, idx t i ∉ Set.range (idx o) := by
      by_contra hn
      apply (show t ≠ o from ht)
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le _ (by rw [o.property, t.property])
      intro x hx
      have hx' : x ∈ Set.range (idx t) := by rw [hr]; exact hx
      obtain ⟨i, rfl⟩ := hx'
      have hh : idx t i ∈ Set.range (idx o) := by
        by_contra he
        exact hn ⟨i, he⟩
      rw [hr] at hh
      exact hh
    obtain ⟨i, hi⟩ := ex
    change (c.submatrix (idx o) (idx t)).det ∈ Q
    rw [Matrix.det_apply']
    apply Q.sum_mem
    intro σ _
    apply Q.mul_mem_left
    apply Q.prod_mem (Finset.mem_univ i)
    exact Ideal.subset_span ⟨σ i, idx t i, hi, rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, j, hj, rfl⟩
    obtain ⟨d, hcd⟩ := hc.exists_right_inv
    let M : Matrix (Fin r) (Fin m) A := c.submatrix (idx o) id
    -- Complete column j by columns of the right inverse of c.
    let B : Matrix (Fin m) (Fin r) A := Matrix.of fun k l =>
      if l = i then (if k = j then 1 else 0) else d k (idx o l)
    have he : M * B = (1 : Matrix (Fin r) (Fin r) A).updateCol i
        (fun x => c (idx o x) j) := by
      ext x y
      by_cases h : y = i
      · subst y
        simp [Matrix.mul_apply, M, B]
      · rw [Matrix.updateCol_ne h]
        calc
          (M * B) x y = (c * d) (idx o x) (idx o y) := by
            simp [M, B, Matrix.mul_apply, h]
          _ = (1 : Matrix (Fin r) (Fin r) A) x y := by
            simp only [hcd, Matrix.one_apply, (idx o).injective.eq_iff]
    have hdet : (M * B).det = c (idx o i) j := by
      rw [he, ← Matrix.cramer_apply, Matrix.cramer_one]
      rfl
    change c (idx o i) j ∈ P
    rw [← hdet, (Matrix.cauchy_binet r m M B).1]
    apply P.sum_mem
    intro t _
    change (c.submatrix (idx o) (idx t)).det * (B.submatrix (idx t) id).det ∈ P
    by_cases ht : t = o
    · subst t
      have hz : (B.submatrix (idx o) id).det = 0 := by
        apply Matrix.det_eq_zero_of_column_eq_zero i
        intro x
        have h : idx o x ≠ j := fun e => hj ⟨x, e⟩
        simp [B, h]
      rw [hz, mul_zero]
      exact P.zero_mem
    · apply P.mul_mem_right
      exact Ideal.subset_span ⟨t, ht, rfl⟩

open scoped TensorProduct

theorem hopfExterior {K A : Type} [Field K] [CommRing A] [HopfAlgebra K A] {m : ℕ}
    (c : Matrix (Fin m) (Fin m) A) (r : ℕ)
    (hε : ∀ i j, Coalgebra.counit (R := K) (c i j) = if i = j then 1 else 0)
    (hΔ : ∀ i j, Coalgebra.comul (R := K) (c i j) =
      ∑ l, TensorProduct.tmul K (c i l) (c l j)) :
    let J := {T : Finset (Fin m) // T.card = r}
    let idx := fun T : J => T.val.orderEmbOfFin T.property
    let d : Matrix J J A := Matrix.of fun i j => (c.submatrix (idx i) (idx j)).det
    (∀ i j, Coalgebra.counit (R := K) (d i j) = if i = j then 1 else 0) ∧
    (∀ i j, Coalgebra.comul (R := K) (d i j) =
      ∑ l, TensorProduct.tmul K (d i l) (d l j)) := by
  classical
  intro J idx d
  constructor
  · let ε := Bialgebra.counitAlgHom K A
    have eh : c.map ε = 1 := Matrix.ext fun i j => (hε i j).trans Matrix.one_apply.symm
    intro U T
    change ε (c.submatrix (idx U) (idx T)).det = _
    rw [AlgHom.map_det]
    change ((c.map ε).submatrix (idx U) (idx T)).det = _
    rw [eh]
    by_cases h : U = T
    · subst T
      rw [Matrix.submatrix_one _ (idx U).injective, Matrix.det_one, ite_eq_left rfl]
    · rw [ite_eq_right h]
      have he : ∃ j ∈ T.val, j ∉ U.val := by
        apply Finset.not_subset.mp
        intro ht
        exact h (Subtype.ext (Finset.eq_of_subset_of_card_le ht
          (by rw [U.property, T.property]))).symm
      obtain ⟨j,hj,hju⟩ := he
      have hi : j ∈ Set.range (idx T) := by
        rw [Finset.range_orderEmbOfFin]
        exact hj
      obtain ⟨x,rfl⟩ := hi
      exact Matrix.det_eq_zero_of_column_eq_zero
        (A := (1 : Matrix (Fin m) (Fin m) K).submatrix (idx U) (idx T)) x
        (fun i => Matrix.one_apply_ne (fun e => hju (e ▸ Finset.orderEmbOfFin_mem U.val U.property i)))
  · let Δ := Bialgebra.comulAlgHom K A
    let L : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeLeft
    let R : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeRight
    have mul (a b : A) : L a * R b = TensorProduct.tmul K a b := by
      simp only [L,R,Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
        mul_one,one_mul]
    have eq : c.map Δ = c.map L * c.map R := by
      apply Matrix.ext
      intro i j
      change Coalgebra.comul (R := K) (c i j) = _
      rw [hΔ, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => (mul _ _).symm
    intro U T
    change Δ (c.submatrix (idx U) (idx T)).det = _
    rw [AlgHom.map_det]
    change ((c.map Δ).submatrix (idx U) (idx T)).det = _
    rw [eq, Matrix.submatrix_mul _ _ (idx U) id (idx T) Function.bijective_id,
      (Matrix.cauchy_binet r m ((c.map L).submatrix (idx U) id)
        ((c.map R).submatrix id (idx T))).1]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [← mul]
    change _ = L (c.submatrix (idx U) (idx V)).det * R (c.submatrix (idx V) (idx T)).det
    rw [AlgHom.map_det,AlgHom.map_det]
    rfl

theorem hopfEnlarge {K A : Type} [Field K] [CommRing A] [HopfAlgebra K A]
    {m : ℕ} {J : Type} [Fintype J] [DecidableEq J] (I : Ideal A)
    (c : Matrix (Fin m) (Fin m) A) (d : Matrix J J A) (o : J)
    (hcε : ∀ i j, Coalgebra.counit (R := K) (c i j) = if i = j then 1 else 0)
    (hcΔ : ∀ i j, Coalgebra.comul (R := K) (c i j) =
      ∑ l, TensorProduct.tmul K (c i l) (c l j))
    (hdε : ∀ i j, Coalgebra.counit (R := K) (d i j) = if i = j then 1 else 0)
    (hdΔ : ∀ i j, Coalgebra.comul (R := K) (d i j) =
      ∑ l, TensorProduct.tmul K (d i l) (d l j))
    (hgen : Algebra.adjoin K (Set.range (fun ij : Fin m × Fin m => c ij.1 ij.2)) = ⊤)
    (hspan : Ideal.span (d o '' {j | j ≠ o}) = I) :
    ∃ (n : ℕ) (o : Fin n) (c : Matrix (Fin n) (Fin n) A),
      (∀ i j, Coalgebra.counit (R := K) (c i j) = if i = j then 1 else 0) ∧
      (∀ i j, Coalgebra.comul (R := K) (c i j) =
        ∑ l, TensorProduct.tmul K (c i l) (c l j)) ∧
      Algebra.adjoin K (Set.range (fun ij : Fin n × Fin n => c ij.1 ij.2)) = ⊤ ∧
      Ideal.span (c o '' {j | j ≠ o}) = I := by
  let M : Matrix (Fin m ⊕ J) (Fin m ⊕ J) A := Matrix.fromBlocks c 0 0 d
  have hε (i j : Fin m ⊕ J) : Coalgebra.counit (R := K) (M i j) =
      if i = j then 1 else 0 := by
    cases i <;> cases j <;> simp [M, hcε, hdε]
  have hΔ (i j : Fin m ⊕ J) : Coalgebra.comul (R := K) (M i j) =
      ∑ l, TensorProduct.tmul K (M i l) (M l j) := by
    rw [Fintype.sum_sum_type]
    cases i <;> cases j <;> simp [M, hcΔ, hdΔ]
  let n := Fintype.card (Fin m ⊕ J)
  let e : (Fin m ⊕ J) ≃ Fin n := Fintype.equivFin _
  let C := M.submatrix e.symm e.symm
  have hC (i j : Fin m ⊕ J) : C (e i) (e j) = M i j := by
    simp [C]
  refine ⟨n, e (Sum.inr o), C, ?_, ?_, ?_, ?_⟩
  · intro i j
    change Coalgebra.counit (R := K) (M (e.symm i) (e.symm j)) = _
    rw [hε]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (show e.symm i ≠ e.symm j from fun he => h (e.symm.injective he)),
        ite_eq_right h]
  · intro i j
    change Coalgebra.comul (R := K) (M (e.symm i) (e.symm j)) = _
    rw [hΔ]
    exact (Equiv.sum_comp e.symm
      (fun l => TensorProduct.tmul K (M (e.symm i) l) (M l (e.symm j)))).symm
  · apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_mono
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨(e (Sum.inl i), e (Sum.inl j)), hC _ _⟩
  · rw [← hspan]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [hC]
      cases i with
      | inl i => exact Ideal.zero_mem _
      | inr i =>
        have hio : i ≠ o := by
          intro h
          subst i
          exact hj rfl
        exact Ideal.subset_span ⟨i, hio, rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hjo : e (Sum.inr j) ≠ e (Sum.inr o) :=
        fun h => hj (Sum.inr.inj (e.injective h))
      exact Ideal.subset_span ⟨e (Sum.inr j), hjo, hC _ _⟩

theorem Conjectures.LanglandsBridges.V3HeightHopfClosedSubgroupRow : (by
  classical
  exact
    ∀ (K A : Type) [Field K] [CommRing A] [HopfAlgebra K A]
      [Algebra.FiniteType K A] (I : Ideal A) [I.IsHopfIdeal K],
    let Δ := Coalgebra.comul (R := K) (A := A)
    let ε := Coalgebra.counit (R := K) (A := A)
    ∃ (n : ℕ) (o : Fin n) (c : Matrix (Fin n) (Fin n) A),
      (∀ i j, ε (c i j) = if i = j then 1 else 0) ∧
      (∀ i j, Δ (c i j) = ∑ l, TensorProduct.tmul K (c i l) (c l j)) ∧
      Algebra.adjoin K (Set.range (fun ij : Fin n × Fin n => c ij.1 ij.2)) = ⊤ ∧
      Ideal.span (c o '' {j | j ≠ o}) = I ∧
      ∀ (B : Type) [CommRing B] [Algebra K B],
        ∃ ρ : WithConv (A →ₐ[K] B) →* Matrix (Fin n) (Fin n) B,
          Function.Injective ρ ∧
          (∀ (x : WithConv (A →ₐ[K] B)) i j, ρ x i j = x.ofConv (c i j)) ∧
          (∀ x : WithConv (A →ₐ[K] B), ((∀ a ∈ I, x.ofConv a = 0) ↔ (∀ j, j ≠ o → ρ x o j = 0))) ∧
          (∀ x : WithConv (A →ₐ[K] B), (∀ a ∈ I, x.ofConv a = 0) →
            IsUnit (ρ x o o) ∧ ∀ y j, ρ (x * y) o j = ρ x o o * ρ y o j) ∧
          ∀ (C : Type) [CommRing C] [Algebra K C] (f : B →ₐ[K] C) (x : WithConv (A →ₐ[K] B)),
            (ρ x).map f = c.map (f.comp x.ofConv)) := by
  classical
  intro K A _ _ _ _ I _ Δ ε
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨S,hS⟩ := I.fg_of_isNoetherianRing
  obtain ⟨U,hU⟩ := Algebra.FiniteType.out (R := K) (A := A)
  obtain ⟨m,b,f,hb,hV,hm,ha⟩ := hopfAdapt K A I (S ∪ U)
  obtain ⟨hcε,hcΔ⟩ := laws258 f hb hm
  obtain ⟨hg,hI⟩ := hopfGrow I hU hS f hb hV hm ha
  let c : Matrix (Fin m) (Fin m) A := Matrix.of fun i j => f (i,j)
  let O := Finset.univ.filter fun i => b i ∉ I
  let r := O.card
  let J := {T : Finset (Fin m) // T.card = r}
  let idx := fun T : J => T.val.orderEmbOfFin T.property
  let o : J := ⟨O,rfl⟩
  let d : Matrix J J A := Matrix.of fun i j => (c.submatrix (idx i) (idx j)).det
  have ho (i) : i ∈ Set.range (idx o) ↔ b i ∉ I := by
    rw [Finset.range_orderEmbOfFin]
    simp [o,O]
  have hs : Ideal.span (d o '' {j | j ≠ o}) = I := by
    refine (hopfMinorSpan c (hopfUnit c hcε hcΔ) o).trans ?_
    refine Eq.trans ?_ hI
    apply congrArg Ideal.span
    ext x
    constructor
    · rintro ⟨i,j,hj,hx⟩
      exact ⟨idx o i,j,(ho _).mp ⟨i,rfl⟩,not_not.mp (mt (ho j).mpr hj),hx⟩
    · rintro ⟨i,j,hi,hj,hx⟩
      obtain ⟨k,rfl⟩ := (ho i).mpr hi
      exact ⟨k,j,fun he => (ho j).mp he hj,hx⟩
  obtain ⟨hdε,hdΔ⟩ := hopfExterior c r hcε hcΔ
  obtain ⟨n,u,g,he,hD,hg',hs'⟩ := hopfEnlarge I c d o hcε hcΔ hdε hdΔ hg hs
  exact ⟨n,u,g,he,hD,hg',hs',hopfFinal he hD hg' hs'⟩
