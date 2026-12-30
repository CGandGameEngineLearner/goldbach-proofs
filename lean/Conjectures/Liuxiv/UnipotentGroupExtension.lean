import Conjectures.Liuxiv.UnipotentPeriodAverage
import Conjectures.Liuxiv.FunctionFieldAdeleObstruction

/-!
# Compact subgroups and compact quotients in a group extension

For the successive unipotent coordinates used in Liu 2612.0205v1,
Theorems 6.10 and 6.11, pp. 141 and 145. A compact family of lifts gives
a compact set of kernel corrections. One compact kernel subgroup suffices
for words of all lengths.
-/

noncomputable section
open Set Topology
open scoped Pointwise
namespace Liuxiv.UnipotentGroupExtension
open UnipotentPeriodAverage

variable {G B : Type*} [Group G] [Group B] [TopologicalSpace G]
  [IsTopologicalGroup G] [TopologicalSpace B] (q : G →* B)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace B] in
theorem saturate (S : Set G) : q ⁻¹' (q '' S) = S * (q.ker : Set G) := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    exact Set.mem_mul.mpr ⟨y,hy,y⁻¹*x, by
      change q (y⁻¹*x) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel], mul_inv_cancel_left _ _⟩
  · intro h
    obtain ⟨y,hy,u,hu,rfl⟩ := Set.mem_mul.mp h
    exact ⟨y,hy, by rw [map_mul, show q u = 1 from hu, mul_one]⟩

theorem projection_open (hq : IsQuotientMap q) : IsOpenMap q := by
  intro U hu
  rw [← hq.isOpen_preimage, saturate]
  exact hu.mul_right

theorem compact_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace X] (p : X → Y) (ho : IsOpenMap p) (hp : Function.Surjective p)
    (C : Set Y) (hc : IsCompact C) :
    ∃ T : Set X, IsCompact T ∧ C ⊆ p '' T := by
  let I := {T : Set X // IsCompact T}
  have : Nonempty I := ⟨⟨∅,isCompact_empty⟩⟩
  let U := fun i : I => p '' interior i.val
  have hcov : C ⊆ ⋃ i, U i := by
    intro y _
    obtain ⟨x,rfl⟩ := hp y
    obtain ⟨A,hA,hx⟩ := exists_compact_mem_nhds x
    exact mem_iUnion.mpr ⟨⟨A,hA⟩,x,mem_interior_iff_mem_nhds.mpr hx,rfl⟩
  have hd : Directed (· ⊆ ·) U := fun i j =>
    ⟨⟨i.val ∪ j.val,i.property.union j.property⟩,
      image_mono (interior_mono subset_union_left),
      image_mono (interior_mono subset_union_right)⟩
  obtain ⟨i,hi⟩ := hc.elim_directed_cover U (fun _ => ho _ isOpen_interior) hcov hd
  exact ⟨i.val,i.property,hi.trans (image_mono interior_subset)⟩

variable [WeaklyLocallyCompactSpace G] (hq : IsQuotientMap q)

include hq in
theorem lift_one (C : Set B) (hc : IsCompact C) :
    ∃ T : Set G, IsCompact T ∧ 1 ∈ T ∧ C ⊆ q '' T := by
  obtain ⟨T,ht,h⟩ := compact_lift q (projection_open q hq) hq.surjective C hc
  exact ⟨insert 1 T, ht.insert 1, mem_insert _ _, h.trans (image_mono (subset_insert _ _))⟩

def liftSet (L : Subgroup q.ker) (T : Set G) : Set G :=
  (Subtype.val '' (L : Set q.ker)) * T

omit [WeaklyLocallyCompactSpace G] [TopologicalSpace B] in
theorem liftSet_compact (L : Subgroup q.ker) (T : Set G)
    (hl : IsCompact (L : Set q.ker)) (ht : IsCompact T) :
    IsCompact (liftSet q L T) :=
  (hl.image continuous_subtype_val).mul ht

omit [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
  [TopologicalSpace B] in
theorem mem_liftSet (L : Subgroup q.ker) (T : Set G) (x : G) :
    x ∈ liftSet q L T ↔ ∃ u ∈ L, ∃ t ∈ T, u.val * t = x := by
  rw [liftSet, Set.mem_mul]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,h⟩
    exact ⟨u,hu,h⟩
  · rintro ⟨u,hu,h⟩
    exact ⟨_,⟨u,hu,rfl⟩,h⟩

omit [WeaklyLocallyCompactSpace G] [TopologicalSpace B] [IsTopologicalGroup G]
  [TopologicalSpace G] in
theorem step (P : Subgroup B) (A T : Set G) (L : Subgroup q.ker)
    (hT : (P : Set B) ⊆ q '' T)
    (hL : (Subtype.val : q.ker → G) ⁻¹' (T * A * T⁻¹) ⊆ L)
    (x y : G) (hx : x ∈ liftSet q L T) (hy : y ∈ A) (hxy : q (x*y) ∈ P) :
    x*y ∈ liftSet q L T := by
  obtain ⟨u,hu,t,ht,rfl⟩ := (mem_liftSet q L T _).mp hx
  obtain ⟨b,hb,he⟩ := hT hxy
  rw [map_mul, map_mul, show q u.val = 1 from u.property, one_mul] at he
  let a : q.ker := ⟨t*y*b⁻¹, by
    change q (t*y*b⁻¹) = 1
    rw [map_mul, map_mul, map_inv, ← he, mul_inv_cancel]⟩
  have ha : a ∈ L := by
    apply hL
    exact Set.mem_mul.mpr ⟨t*y,Set.mem_mul.mpr ⟨t,ht,y,hy,rfl⟩,
      b⁻¹,Set.mem_inv.mpr (by rwa [inv_inv]),rfl⟩
  refine (mem_liftSet q L T _).mpr ⟨u*a,L.mul_mem hu ha,b,hb,?_⟩
  change u.val * (t*y*b⁻¹) * b = u.val * t * y
  rw [mul_assoc, inv_mul_cancel_right, mul_assoc]

omit [WeaklyLocallyCompactSpace G] [TopologicalSpace B] [IsTopologicalGroup G]
  [TopologicalSpace G] in
theorem words (P : Subgroup B) (A T : Set G) (L : Subgroup q.ker)
    (hA : q '' A ⊆ P) (h1 : 1 ∈ T) (hT : (P : Set B) ⊆ q '' T)
    (hL : (Subtype.val : q.ker → G) ⁻¹' (T * (A ∪ A⁻¹) * T⁻¹) ⊆ L) :
    (Subgroup.closure A : Set G) ⊆ liftSet q L T := by
  have hP : Subgroup.closure A ≤ P.comap q :=
    (Subgroup.closure_le _).mpr fun _ hy => hA (Set.mem_image_of_mem _ hy)
  intro x hx
  refine Subgroup.closure_induction_right (s := A) (p := fun x _ => x ∈ liftSet q L T)
    ?_ ?_ ?_ hx
  · exact (mem_liftSet q L T _).mpr ⟨1,L.one_mem,1,h1,one_mul _⟩
  · intro g hg a ha he
    exact step q P _ T L hT hL g a he (Or.inl ha)
      (hP ((Subgroup.closure A).mul_mem hg (Subgroup.subset_closure ha)))
  · intro g hg a ha he
    exact step q P _ T L hT hL g a⁻¹ he (Or.inr (Set.mem_inv.mpr (by rwa [inv_inv])))
      (hP ((Subgroup.closure A).mul_mem hg
        ((Subgroup.closure A).inv_mem (Subgroup.subset_closure ha))))

variable [T1Space B] (hK : UnipotentPeriodAverage.CompactExhaustion q.ker)
  (hB : UnipotentPeriodAverage.CompactExhaustion B)

include hq hK hB in
theorem compact_generated (A : Set G) (hc : IsCompact A) :
    ∃ C : Set G, IsCompact C ∧ (Subgroup.closure A : Set G) ⊆ C := by
  obtain ⟨P,_,hp,hA⟩ := hB _ (hc.image hq.continuous)
  obtain ⟨T,ht,h1,hT⟩ := lift_one q hq _ hp
  have hclosed : IsClosed (q.ker : Set G) := isClosed_singleton.preimage hq.continuous
  have hd : IsCompact ((Subtype.val : q.ker → G) ⁻¹' (T * (A ∪ A⁻¹) * T⁻¹)) :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage ((ht.mul (hc.union hc.inv)).mul ht.inv)
  obtain ⟨L,_,hl,hL⟩ := hK _ hd
  exact ⟨_,liftSet_compact q L T hl ht, words q P A T L hA h1 hT hL⟩

include hq hK hB in
theorem extension : UnipotentPeriodAverage.CompactExhaustion G := by
  intro C hc
  obtain ⟨A,ha,hi⟩ := exists_compact_superset (hc.insert 1)
  have h : insert (1 : G) C ⊆ Subgroup.closure A :=
    (hi.trans interior_subset).trans Subgroup.subset_closure
  have ho := (Subgroup.closure A).isOpen_of_mem_nhds (g := 1)
    (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (hi (mem_insert _ _)))
      Subgroup.subset_closure)
  obtain ⟨D,hd,hs⟩ := compact_generated q hq hK hB A ha
  exact ⟨_,ho,hd.of_isClosed_subset ((Subgroup.closure A).isClosed_of_isOpen ho) hs,
    (subset_insert _ _).trans h⟩

variable (Γ : Subgroup G) [IsTopologicalGroup B]
  [CompactSpace (B ⧸ Γ.map q)] [CompactSpace (q.ker ⧸ Γ.subgroupOf q.ker)]

omit [T1Space B] in
include hq hB hK in
theorem representatives :
    ∃ C : Set G, IsCompact C ∧ ∀ x : G, ∃ γ ∈ Γ, ∃ c ∈ C, x = γ * c := by
  obtain ⟨P,hp,hP⟩ := compact_representatives (Γ.map q) hB
  obtain ⟨T,ht,hT⟩ := compact_lift q (projection_open q hq) hq.surjective _ hp
  obtain ⟨L,hl,hL⟩ := compact_representatives (Γ.subgroupOf q.ker) hK
  refine ⟨_,liftSet_compact q L T hl ht,fun x => ?_⟩
  obtain ⟨b,hb,w,he⟩ := hP (q x)
  obtain ⟨γ,hγ,rfl⟩ := Subgroup.mem_map.mp hb
  obtain ⟨t,ht,het⟩ := hT w.property
  let a : q.ker := ⟨γ⁻¹ * x * t⁻¹, by
    change q (γ⁻¹ * x * t⁻¹) = 1
    rw [map_mul,map_mul,map_inv,map_inv,he,het,inv_mul_cancel_left,mul_inv_cancel]⟩
  obtain ⟨δ,hδ,u,hu⟩ := hL a
  refine ⟨γ * δ.val,Γ.mul_mem hγ hδ,u.val.val * t,
    (mem_liftSet q L T _).mpr ⟨u.val,u.property,t,ht,rfl⟩,?_⟩
  have he' : γ⁻¹ * x * t⁻¹ = δ.val * u.val.val := congrArg Subtype.val hu
  rw [mul_assoc γ,← mul_assoc δ.val,← he', inv_mul_cancel_right, mul_inv_cancel_left]

omit [T1Space B] in
include hq hB hK in
theorem quotient_compact : CompactSpace (G ⧸ Γ) := by
  obtain ⟨C,hc,h⟩ := representatives q hq hK hB Γ
  let p : G → G ⧸ Γ := QuotientGroup.mk
  have hcov : p '' C⁻¹ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨γ,hγ,c,hc,he⟩ := h x⁻¹
    refine ⟨c⁻¹,Set.mem_inv.mpr (by rwa [inv_inv]),QuotientGroup.eq.mpr ?_⟩
    rw [show x = c⁻¹ * γ⁻¹ from by simpa only [inv_inv,mul_inv_rev] using congrArg Inv.inv he,
      inv_mul_cancel_left]
    exact Γ.inv_mem hγ
  exact isCompact_univ_iff.mp (hcov ▸ hc.inv.image (QuotientGroup.continuous_mk (N := Γ)))

include hq hK hB in
theorem extension_representatives :
    ∃ L : Subgroup G, IsOpen (L : Set G) ∧ IsCompact (L : Set G) ∧
      ∀ x : G, ∃ γ ∈ Γ, ∃ a : L, x = γ * a.val := by
  obtain ⟨C,hc,h⟩ := representatives q hq hK hB Γ
  obtain ⟨L,ho,hl,hsub⟩ := extension q hq hK hB _ hc
  refine ⟨L,ho,hl,fun x => ?_⟩
  obtain ⟨γ,hγ,c,hc,he⟩ := h x
  exact ⟨γ,hγ,⟨c,hsub hc⟩,he⟩

section Exponents

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace B]
  [WeaklyLocallyCompactSpace G] [T1Space B] [IsTopologicalGroup B] in
theorem exponent_extension {m n : ℕ} (hb : ∀ b : B, b^m = 1)
    (hk : ∀ u : q.ker, u^n = 1) (x : G) : x^(m*n) = 1 := by
  let y : q.ker := ⟨x^m, by rw [MonoidHom.mem_ker, map_pow,hb]⟩
  rw [pow_mul]
  exact congrArg Subtype.val (hk y)

omit [IsTopologicalGroup G] [TopologicalSpace B]
  [WeaklyLocallyCompactSpace G] [T1Space B] [IsTopologicalGroup B] in
theorem character_extension_lc {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hb : ∀ b : B, b^m = 1) (hk : ∀ u : q.ker, u^n = 1)
    (χ : G →* ℂ) (hc : Continuous χ) : IsLocallyConstant χ :=
  character_lc χ hc (Nat.mul_pos hm hn) (exponent_extension q hb hk)

end Exponents

section Products
variable {V : Type*} [Group V] [TopologicalSpace V]
  (ι : Type*) [Finite ι]

theorem pi_exhaustion (hv : UnipotentPeriodAverage.CompactExhaustion V) :
    UnipotentPeriodAverage.CompactExhaustion (ι → V) := by
  intro C hc
  choose L ho hl hs using fun i : ι => hv _ (hc.image (continuous_apply i))
  refine ⟨Subgroup.pi Set.univ L, ?_, ?_, ?_⟩
  · exact isOpen_set_pi Set.finite_univ (fun i _ => ho i)
  · exact isCompact_univ_pi hl
  · intro x hx i _
    exact hs i (Set.mem_image_of_mem _ hx)

variable [IsTopologicalGroup V] (Δ : Subgroup V)

omit [Finite ι] in
theorem pi_quotient [CompactSpace (V ⧸ Δ)] (hv : UnipotentPeriodAverage.CompactExhaustion V) :
    CompactSpace ((ι → V) ⧸ Subgroup.pi Set.univ (fun _ => Δ)) := by
  obtain ⟨L,hl,hrep⟩ := compact_representatives Δ hv
  let H : Subgroup (ι → V) := Subgroup.pi Set.univ (fun _ => Δ)
  let D : Subgroup (ι → V) := Subgroup.pi Set.univ (fun _ => L)
  have hd : IsCompact (D : Set (ι → V)) := isCompact_univ_pi (fun _ => hl)
  have hcov : (QuotientGroup.mk (s := H)) '' (D : Set (ι → V)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    choose γ hγ u hu using fun i => hrep (x i)⁻¹
    refine ⟨fun i => (u i).val⁻¹,fun i _ => L.inv_mem (u i).property,
      QuotientGroup.eq.mpr ?_⟩
    intro i _
    change ((u i).val⁻¹)⁻¹ * x i ∈ Δ
    have he : x i = (u i).val⁻¹ * (γ i)⁻¹ := by
      simpa only [inv_inv,mul_inv_rev] using congrArg Inv.inv (hu i)
    rw [he,inv_mul_cancel_left]
    exact Δ.inv_mem (hγ i)
  exact isCompact_univ_iff.mp (hcov ▸ hd.image (QuotientGroup.continuous_mk (N := H)))

end Products

section Adele

open FunctionFieldAdeleCocompact FunctionFieldAdeleObstruction
  PrincipalAdeleDiscreteness FunctionFieldRiemannInequality
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  (h : IsGlobalFunctionField k F)

abbrev AdeleAdd (k F : Type*) [Field k] [Field F] [Algebra k F] :=
  Multiplicative (FunctionFieldAdeleRing k F)

def adelicLevel (D : GlobalFunctionFieldPlace k F →₀ ℤ) : Subgroup (AdeleAdd k F) :=
  AddSubgroup.toSubgroup (boxGroup h D)

def rational : Subgroup (AdeleAdd k F) := AddSubgroup.toSubgroup (principalAdeles h)

theorem adelicLevel_open (D : GlobalFunctionFieldPlace k F →₀ ℤ) :
    IsOpen (adelicLevel h D : Set (AdeleAdd k F)) :=
  isOpen_box h D

theorem adelicLevel_compact (D : GlobalFunctionFieldPlace k F →₀ ℤ) :
    IsCompact (adelicLevel h D : Set (AdeleAdd k F)) :=
  isCompact_box h D

include h in
theorem adele_exhaustion : UnipotentPeriodAverage.CompactExhaustion (AdeleAdd k F) := by
  intro C hc
  let U := fun D => (adelicLevel h D : Set (AdeleAdd k F))
  have hcov : C ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨D,hd⟩ := exists_box h x.toAdd
    exact Set.mem_iUnion.mpr ⟨D,hd⟩
  have hd : Directed (· ⊆ ·) U := fun D E =>
    ⟨D ⊔ E,box_mono h _ _ le_sup_left,box_mono h _ _ le_sup_right⟩
  obtain ⟨D,hs⟩ := hc.elim_directed_cover U (adelicLevel_open h) hcov hd
  exact ⟨_,adelicLevel_open h D,adelicLevel_compact h D,hs⟩

theorem adele_quotient : CompactSpace (AdeleAdd k F ⧸ rational h) := by
  obtain ⟨D,_,hd⟩ := exists_maximizer h
  have hcov : (QuotientGroup.mk (s := rational h)) '' (adelicLevel h D : Set (AdeleAdd k F)) =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a,ha⟩ := covers_of_defect_eq h D hd x.toAdd
    refine ⟨Multiplicative.ofAdd (x.toAdd - diagonalEmbedding h a),ha,QuotientGroup.eq.mpr ?_⟩
    change -(x.toAdd - diagonalEmbedding h a) + x.toAdd ∈ principalAdeles h
    rw [neg_sub,sub_add_cancel]
    exact ⟨a,rfl⟩
  exact isCompact_univ_iff.mp (hcov ▸ (adelicLevel_compact h D).image
    (QuotientGroup.continuous_mk (N := rational h)))

theorem vector_quotient (ι : Type*) :
    CompactSpace ((ι → AdeleAdd k F) ⧸ Subgroup.pi Set.univ (fun _ => rational h)) := by
  have := adele_quotient h
  exact pi_quotient ι _ (adele_exhaustion h)

end Adele

end Liuxiv.UnipotentGroupExtension
end
