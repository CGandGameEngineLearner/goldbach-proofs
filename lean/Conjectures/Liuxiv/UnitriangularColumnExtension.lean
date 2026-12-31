import Conjectures.Liuxiv.UnitriangularWhittakerCharacter

/-!
# Last-column extension for upper unitriangular groups

Liu, 2612.0205v1, pp. 62 and 145. Removing the last row and
column has a continuous section. The kernel is a vector group.
The section and the kernel coordinates keep track of the subring
that will give the rational lattice in the adelic group.
-/

noncomputable section
namespace Liuxiv.UnitriangularColumnExtension
open Matrix UnitriangularWhittakerCharacter Topology

variable {n : ℕ} {R : Type*} [CommRing R]

def ofMatrix (a : Matrix (Fin n) (Fin n) R) (ht : a.IsUpperTriangular)
    (hd : ∀ i, a i i = 1) : upper n R :=
  ⟨SpecialLinearGroup.toGL ⟨a, by rw [det_of_isUpperTriangular ht]; simp [hd]⟩,ht,hd⟩

theorem val_ofMatrix (a : Matrix (Fin n) (Fin n) R) (ht : a.IsUpperTriangular)
    (hd : ∀ i, a i i = 1) : (ofMatrix a ht hd).val.val = a := rfl

theorem ext {x y : upper n R} (h : ∀ i j, x.val.val i j = y.val.val i j) :
    x = y :=
  Subtype.ext (Units.ext (Matrix.ext h))

def corner (g : upper (n+1) R) : upper n R :=
  ofMatrix (g.val.val.submatrix Fin.castSucc Fin.castSucc)
    (fun _ _ h => g.property.1 (Fin.castSucc_lt_castSucc_iff.mpr h))
    (fun _ => g.property.2 _)

theorem corner_apply (g : upper (n+1) R) (i j : Fin n) :
    (corner g).val.val i j = g.val.val i.castSucc j.castSucc := rfl

def column (g : upper (n+1) R) (i : Fin n) : R :=
  g.val.val i.castSucc (Fin.last n)

theorem column_apply (g : upper (n+1) R) (i : Fin n) :
    column g i = g.val.val i.castSucc (Fin.last n) := rfl

theorem last_row (g : upper (n+1) R) (j : Fin n) :
    g.val.val (Fin.last n) j.castSucc = 0 := g.property.1 (Fin.castSucc_lt_last j)

theorem corner_mul (g h : upper (n+1) R) : corner (g*h) = corner g * corner h := by
  apply ext
  intro i j
  change (g.val.val * h.val.val) i.castSucc j.castSucc =
    ((corner g).val.val * (corner h).val.val) i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, last_row, mul_zero, add_zero, Matrix.mul_apply]
  rfl

def drop : upper (n+1) R →* upper n R :=
  MonoidHom.mk' corner corner_mul

theorem drop_apply (g : upper (n+1) R) : drop g = corner g := rfl

theorem column_mul (g h : upper (n+1) R) (i : Fin n) :
    column (g*h) i = (∑ j : Fin n, (drop g).val.val i j * column h j) + column g i := by
  change (g.val.val * h.val.val) i.castSucc (Fin.last n) = _
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, h.property.2, mul_one]
  rfl

theorem column_one : column (1 : upper (n+1) R) = 0 := by
  funext i
  exact Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne

theorem ext_column {g h : upper (n+1) R} (hd : drop g = drop h) (hc : column g = column h) :
    g = h := by
  apply ext
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rw [g.property.2, h.property.2]
    | cast j => rw [last_row, last_row]
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun x : upper n R => x.val.val i j) hd

def block (g : upper n R) (v : Fin n → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i => Fin.lastCases (motive := fun _ => Fin (n+1) → R)
    (Fin.snoc (α := fun _ => R) (fun _ : Fin n => 0) 1)
    (fun k => Fin.snoc (α := fun _ => R) (g.val.val k) (v k)) i

theorem block_triangular (g : upper n R) (v : Fin n → R) :
    (block g v).IsUpperTriangular := by
  intro i j h
  change j < i at h
  induction j using Fin.lastCases with
  | last => exact ((Fin.le_last i).not_gt h).elim
  | cast j =>
    induction i using Fin.lastCases with
    | last => simp [block]
    | cast i =>
      simpa [block] using g.property.1 (Fin.castSucc_lt_castSucc_iff.mp h)

def join (g : upper n R) (v : Fin n → R) : upper (n+1) R :=
  ofMatrix _ (block_triangular g v) (by
    intro i
    induction i using Fin.lastCases with
    | last => simp [block]
    | cast i => simp [block,g.property.2])

theorem join_val (g : upper n R) (v : Fin n → R) :
    (join g v).val.val = block g v := rfl

theorem drop_join (g : upper n R) (v : Fin n → R) : drop (join g v) = g := by
  apply ext
  intro i j
  change block g v i.castSucc j.castSucc = _
  simp [block]

theorem column_join (g : upper n R) (v : Fin n → R) : column (join g v) = v := by
  funext i
  change block g v i.castSucc (Fin.last n) = _
  simp [block]

theorem join_drop (g : upper (n+1) R) : join (drop g) (column g) = g :=
  ext_column (drop_join _ _) (column_join _ _)

def sectionHom : upper n R →* upper (n+1) R :=
  MonoidHom.mk' (fun g => join g 0) (by
    intro g h
    apply ext_column
    · rw [map_mul, drop_join, drop_join, drop_join]
    · funext i
      rw [column_mul]
      simp [column_join])

theorem section_apply (g : upper n R) : sectionHom g = join g 0 := rfl

theorem split : Function.RightInverse (sectionHom : upper n R → upper (n+1) R) drop :=
  fun g => drop_join g 0

theorem column_kernel (g h : (drop (n := n) (R := R)).ker) :
    column (g.val * h.val) = column g.val + column h.val := by
  funext i
  have hg : drop g.val = 1 := g.property
  rw [column_mul,hg]
  change (∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) R) i j * column h.val j) + _ = _
  simp [Matrix.one_apply, add_comm]

def kernelEquiv : (drop (n := n) (R := R)).ker ≃* (Fin n → Multiplicative R) where
  toFun g := fun i => Multiplicative.ofAdd (column g.val i)
  invFun v := ⟨join 1 (fun i => (v i).toAdd),drop_join _ _⟩
  left_inv g := by
    apply Subtype.ext
    apply ext_column
    · exact (drop_join _ _).trans (show drop g.val = 1 from g.property).symm
    · exact column_join _ _
  right_inv v := by
    funext i
    exact congrArg Multiplicative.ofAdd (congrFun (column_join 1 (fun i => (v i).toAdd)) i)
  map_mul' g h := by
    funext i
    exact congrArg Multiplicative.ofAdd (congrFun (column_kernel g h) i)

theorem kernel_apply (g : (drop (n := n) (R := R)).ker) (i : Fin n) :
    (kernelEquiv g i).toAdd = column g.val i := rfl

theorem inverse_val (g : upper n R) : (g⁻¹).val.val = g.val.val.adjugate := by
  change (g.val⁻¹).val = _
  rw [GeneralLinearGroup.coe_inv, Matrix.inv_def, UnitriangularWhittakerCharacter.det_one, Ring.inverse_one, one_smul]

variable (S : Subring R)

theorem inverse_entries (g : upper n R) (hg : g.val.val ∈ S.matrix) : (g⁻¹).val.val ∈ S.matrix := by
  let a := Matrix.of fun i j => (⟨g.val.val i j, hg i j⟩ : S)
  have he : S.subtype.mapMatrix a = g.val.val := rfl
  rw [inverse_val, ← he, ← RingHom.map_adjugate]
  exact fun i j => (a.adjugate i j).property

def lattice (S : Subring R) (n : ℕ) : Subgroup (upper n R) where
  carrier := {g | g.val.val ∈ S.matrix}
  one_mem' := S.matrix.one_mem
  mul_mem' := fun ha hb => S.matrix.mul_mem ha hb
  inv_mem' := fun hg => inverse_entries S _ hg

theorem mem_lattice (g : upper n R) :
    g ∈ lattice S n ↔ ∀ i j, g.val.val i j ∈ S := Iff.rfl

theorem join_lattice (g : upper n R) (v : Fin n → R) :
    join g v ∈ lattice S (n+1) ↔ g ∈ lattice S n ∧ ∀ i, v i ∈ S := by
  constructor
  · intro h
    constructor
    · intro i j
      have ht := h i.castSucc j.castSucc
      change block g v i.castSucc j.castSucc ∈ S at ht
      simpa [block] using ht
    · intro i
      have ht := h i.castSucc (Fin.last n)
      change block g v i.castSucc (Fin.last n) ∈ S at ht
      simpa [block] using ht
  · rintro ⟨hg,hv⟩ i j
    change block g v i j ∈ S
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases <;> simp [block]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [block] using hv i
      | cast j => simpa [block] using hg i j

theorem lattice_iff (g : upper (n+1) R) :
    g ∈ lattice S (n+1) ↔ drop g ∈ lattice S n ∧ ∀ i, column g i ∈ S := by
  simpa only [join_drop] using join_lattice S (drop g) (column g)

theorem map_lattice : (lattice S (n+1)).map drop = lattice S n := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ((lattice_iff S x).mp hx).1
  · intro g hg
    exact ⟨join g 0,(join_lattice S _ _).mpr ⟨hg,fun _ => S.zero_mem⟩,drop_join g 0⟩

theorem kernel_lattice :
    (lattice S (n+1)).subgroupOf drop.ker =
      (Subgroup.pi Set.univ (fun _ : Fin n => S.toAddSubgroup.toSubgroup)).comap
        kernelEquiv.toMonoidHom := by
  apply Subgroup.ext
  intro g
  change g.val ∈ lattice S (n+1) ↔ ∀ i ∈ Set.univ, column g.val i ∈ S
  rw [lattice_iff, show drop g.val = 1 from g.property]
  simp

theorem lattice_integral (g : upper n R) :
    g ∈ lattice S n ↔ g.val ∈ (GeneralLinearGroup.map S.subtype).range := by
  constructor
  · intro h
    let a := Matrix.of fun i j => (⟨g.val.val i j, h i j⟩ : S)
    have ht : a.IsUpperTriangular := fun _ _ hij => Subtype.ext (g.property.1 hij)
    have hd : ∀ i, a i i = 1 := fun i => Subtype.ext (g.property.2 i)
    exact ⟨(ofMatrix a ht hd).val, Units.ext rfl⟩
  · rintro ⟨b,hb⟩ i j
    rw [← hb,GeneralLinearGroup.map_apply]
    exact (b.val i j).property

variable [TopologicalSpace R]

theorem continuous_of_entries [IsTopologicalRing R] {X : Type*} [TopologicalSpace X]
    {f : X → upper n R}
    (h : ∀ i j, Continuous fun x => (f x).val.val i j) : Continuous f := by
  have hc : Continuous (fun x => (f x).val.val) := continuous_matrix h
  apply continuous_induced_rng.mpr
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  change Continuous fun x => ((f x)⁻¹).val.val
  simp_rw [inverse_val]
  exact hc.matrix_adjugate

theorem continuous_drop [IsTopologicalRing R] : Continuous (drop (n := n) (R := R)) := by
  apply continuous_of_entries
  intro i j
  exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i.castSucc j.castSucc

theorem continuous_column : Continuous (column (n := n) (R := R)) := by
  refine continuous_pi fun i => ?_
  exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i.castSucc (Fin.last n)

theorem continuous_join [IsTopologicalRing R] : Continuous fun p : upper n R × (Fin n → R) => join p.1 p.2 := by
  apply continuous_of_entries
  intro i j
  change Continuous fun p : upper n R × (Fin n → R) => block p.1 p.2 i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases <;> simp only [block,Matrix.of_apply,Fin.lastCases_last,
      Fin.snoc_castSucc,Fin.snoc_last] <;> exact continuous_const
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [block,Matrix.of_apply,Fin.lastCases_castSucc,Fin.snoc_last]
      exact (continuous_apply i).comp continuous_snd
    | cast j =>
      simp only [block,Matrix.of_apply,Fin.lastCases_castSucc,Fin.snoc_castSucc]
      exact (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_elem i j

def splitHomeo [IsTopologicalRing R] : upper (n+1) R ≃ₜ (upper n R × (Fin n → R)) where
  toFun g := (drop g,column g)
  invFun p := join p.1 p.2
  left_inv := join_drop
  right_inv p := Prod.ext (drop_join p.1 p.2) (column_join p.1 p.2)
  continuous_toFun := continuous_drop.prodMk continuous_column
  continuous_invFun := continuous_join

theorem section_continuous [IsTopologicalRing R] : Continuous (sectionHom (n := n) (R := R)) :=
  continuous_join.comp (continuous_id.prodMk continuous_const)

theorem quotient_drop [IsTopologicalRing R] : IsQuotientMap (drop (n := n) (R := R)) :=
  IsQuotientMap.of_inverse section_continuous continuous_drop split

theorem open_drop [IsTopologicalRing R] : IsOpenMap (drop (n := n) (R := R)) :=
  isOpenMap_fst.comp splitHomeo.isOpenMap

def kernelHomeo [IsTopologicalRing R] : (drop (n := n) (R := R)).ker ≃ₜ* (Fin n → Multiplicative R) where
  __ := kernelEquiv
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    have hc : Continuous (fun g : (drop (n := n) (R := R)).ker => column g.val i) :=
      (continuous_apply i).comp ((continuous_column (R := R) (n := n)).comp continuous_subtype_val)
    exact continuous_ofAdd.comp hc
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact continuous_join.comp
      (continuous_const.prodMk (continuous_pi fun i => continuous_toAdd.comp (continuous_apply i)))

variable [IsTopologicalRing R]

theorem locally_compact [WeaklyLocallyCompactSpace R] :
    WeaklyLocallyCompactSpace (upper n R) := by
  induction n with
  | zero =>
    have : Subsingleton (upper 0 R) :=
      ⟨fun _ _ => ext fun i => Fin.elim0 i⟩
    infer_instance
  | succ n ih =>
    have : WeaklyLocallyCompactSpace (upper n R) := ih
    exact (splitHomeo (n := n) (R := R)).isClosedEmbedding.weaklyLocallyCompactSpace

theorem kernel_closed :
    IsClosedEmbedding (kernelEquiv (n := n) (R := R)) :=
  (kernelHomeo (n := n) (R := R)).toHomeomorph.isClosedEmbedding

omit [IsTopologicalRing R] in
theorem lattice_discrete [DiscreteTopology S] : DiscreteTopology (lattice S n) := by
  let a : lattice S n → Fin n → Fin n → S :=
    fun x i j => ⟨x.val.val.val i j,x.property i j⟩
  have ha : Continuous a := by
    refine continuous_pi fun i => continuous_pi fun j => Continuous.subtype_mk ?_ _
    fun_prop
  apply DiscreteTopology.of_continuous_injective ha
  intro x y h
  exact Subtype.ext (ext fun i j => congrArg (fun v : Fin n → Fin n → S => (v i j).val) h)

omit [IsTopologicalRing R] in
theorem lattice_open (hs : IsOpen (S : Set R)) : IsOpen (lattice S n : Set (upper n R)) := by
  have he : (lattice S n : Set (upper n R)) = ⋂ i, ⋂ j, {x | x.val.val i j ∈ S} := by
    ext x
    simp [mem_lattice]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    hs.preimage ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j)

theorem splitHomeo_apply (g : upper (n+1) R) :
    splitHomeo g = (drop g,column g) := rfl

theorem kernelHomeo_apply (g : (drop (n := n) (R := R)).ker) :
    kernelHomeo g = kernelEquiv g := rfl

theorem lattice_compact (hs : IsCompact (S : Set R)) :
    IsCompact (lattice S n : Set (upper n R)) := by
  induction n with
  | zero =>
    have : Subsingleton (upper 0 R) := ⟨fun _ _ => ext fun i => Fin.elim0 i⟩
    exact Set.finite_univ.subset (Set.subset_univ _) |>.isCompact
  | succ n ih =>
    let V := Set.univ.pi (fun _ : Fin n => (S : Set R))
    have hv : IsCompact V := isCompact_univ_pi (fun _ => hs)
    have he : (lattice S (n+1) : Set (upper (n+1) R)) =
        splitHomeo ⁻¹' ((lattice S n : Set (upper n R)) ×ˢ V) := by
      ext g
      change g ∈ lattice S (n+1) ↔ (drop g ∈ lattice S n ∧ ∀ i ∈ Set.univ, column g i ∈ S)
      simp only [lattice_iff,Set.mem_univ,forall_const]
    rw [he]
    exact splitHomeo.isClosedEmbedding.isCompact_preimage (ih.prod hv)

end Liuxiv.UnitriangularColumnExtension
