import Mathlib
namespace WT
noncomputable section
open MeasureTheory Filter Topology Set

open IntermediateField
section Kras
variable (K : Type) [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]
    {k : Type} [NormedField k] [NormedAlgebra K k] [Algebra.IsAlgebraic K k]

lemma close_single (x : k) : ∀ᶠ y in 𝓝 x, x ∈ K⟮y⟯ := by
  classical
  let C := AlgebraicClosure K
  letI : NontriviallyNormedField C := spectralNorm.nontriviallyNormedField K C
  letI : NormedAlgebra K C := spectralNorm.normedAlgebra K C
  let j : k →ₐ[K] C := IsAlgClosed.lift
  algebraize [j.toRingHom]
  letI : NormedAlgebra k C := spectralNorm.normedAlgebra' K k C
  have hx : IsIntegral K (j x) := Algebra.IsIntegral.isIntegral _
  let T := ((minpoly K (j x)).aroots C).toFinset
  have he : ∀ᶠ y in 𝓝 x, ∀ z ∈ (T : Set C), j x ≠ z → ‖j x - j y‖ < ‖j x - z‖ := by
    rw [Filter.eventually_all_finite T.finite_toSet]
    intro z hz
    by_cases e : j x = z
    · exact Eventually.of_forall (fun _ hn => (hn e).elim)
    have hc : Continuous j := continuous_algebraMap k C
    have hd : Tendsto (fun y => ‖j x - j y‖) (𝓝 x) (𝓝 ‖j x - j x‖) := (continuous_const.sub hc).norm.continuousAt
    exact (hd.eventually (gt_mem_nhds (by
      simpa using norm_pos_iff.mpr (sub_ne_zero.mpr e) :
        ‖j x - j x‖ < ‖j x - z‖))).mono fun _ h _ => h
  filter_upwards [he] with y hy
  suffices this : j x ∈ K⟮j y⟯ by
    simpa [← Set.image_singleton, ← IntermediateField.adjoin_map] using! this
  refine IsKrasner.krasner (minpoly.irreducible hx).separable (IsAlgClosed.splits _)
    (Algebra.IsIntegral.isIntegral _) ?_
  intro z hz
  exact hy z (Multiset.mem_toFinset.mpr ((isConjRoot_iff_mem_minpoly_aroots hx).mp hz))


lemma local_range {U ι : Type} [TopologicalSpace U] [BaireSpace U] [Nonempty U]
    [CompactSpace U] [Finite ι] (f : U → ι → k) (hf : Continuous f) :
    ∃ s : Finset k, ∃ V : Set U, IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V,∀ i,f x i ∈ IntermediateField.adjoin K (s:Set k) := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨T,ht,hT⟩ := (isCompact_range hf).isSeparable
  haveI := ht.to_subtype
  let F := fun y : T => IntermediateField.adjoin K (range y.val)
  let S := fun y : T => {x | ∀ i,f x i ∈ F y}
  have hc (y : T) : IsClosed (S y) := by
    haveI : FiniteDimensional K (F y) :=
      IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
    have hB : IsClosed (F y : Set k) := (F y).toSubalgebra.toSubmodule.closed_of_finiteDimensional
    have e : S y = ⋂ i, (fun x => f x i) ⁻¹' (F y : Set k) := by ext; simp [S]
    rw [e]
    exact isClosed_iInter (fun i => hB.preimage ((continuous_apply i).comp hf))
  have hu : ⋃ y, S y = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    have hx := mem_closure_iff_frequently.mp (hT (mem_range_self x))
    have h : ∀ᶠ y in 𝓝 (f x), ∀ i,f x i ∈ K⟮y i⟯ :=
      eventually_all.mpr (fun i => by
        have hc : Tendsto (fun y : ι → k => y i) (𝓝 (f x)) (𝓝 (f x i)) :=
          (continuous_apply i).continuousAt
        exact hc.eventually (p:=fun z => f x i ∈ K⟮z⟯) (close_single K _))
    obtain ⟨y,hy,he⟩ := (hx.and_eventually h).exists
    refine mem_iUnion.mpr ⟨⟨y,hy⟩,fun i => ?_⟩
    exact IntermediateField.adjoin.mono K _ (range y) (singleton_subset_iff.mpr (mem_range_self i)) (he i)
  obtain ⟨y,hy⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  refine ⟨Finset.univ.image y.val,interior (S y),isOpen_interior,hy,?_⟩
  simp only [Finset.coe_image,Finset.coe_univ,image_univ]
  exact fun x h => interior_subset h

end Kras


section Window
variable {k W : Type} [Field k] [Group W] {n : ℕ}
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
def Windows (n : ℕ) (t : W → k) :=
  ∀ m:ℕ, ∀ y:Fin m → W, ∃ A:Fin m → Mat k n, ∀ i j, Matrix.trace (A i * A j) = t (y i * y j)
variable {t : W → k}

lemma Windows.family (ht : Windows n t) {I : Type} [Fintype I] (y : I → W) :
    ∃ A : I → Mat k n, ∀ i j, Matrix.trace (A i * A j) = t (y i * y j) := by
  let e := Fintype.equivFin I
  obtain ⟨A,hA⟩ := ht _ (y ∘ e.symm)
  exact ⟨A ∘ e,fun i j => by simpa using hA (e i) (e j)⟩

lemma Windows.cyc (ht : Windows n t) (x y : W) : t (x*y) = t (y*x) := by
  obtain ⟨A,hA⟩ := ht.family (fun b : Bool => if b then x else y)
  exact (hA true false).symm.trans ((Matrix.trace_mul_comm _ _).trans (hA false true))

def arr (t : W → k) {I : Type} (a b : I → W) : Matrix I I k :=
  Matrix.of fun i j => t (a i * b j)

lemma Windows.bound (ht : Windows n t) {I : Type} [Fintype I] [DecidableEq I]
    (a b : I → W) (h : IsUnit (arr t a b)) : Fintype.card I ≤ n*n := by
  obtain ⟨A,hA⟩ := ht.family (Sum.elim a b)
  have hl : LinearIndependent k (fun i => A (Sum.inl i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hh : LinearIndependent k (fun i j => t (a i * b j)) := Matrix.linearIndependent_rows_of_isUnit h
    rw [Fintype.linearIndependent_iff] at hh
    refine hh f ?_
    ext j
    have e := congrArg (fun X : Mat k n => Matrix.trace (X * A (Sum.inr j))) hf
    simp only [Finset.sum_mul,zero_mul,Matrix.trace_zero,Matrix.trace_sum,smul_mul_assoc,
      Matrix.trace_smul,hA,Sum.elim_inl,Sum.elim_inr] at e
    simpa [Finset.sum_apply,arr,Matrix.row] using e
  simpa [Mat,Module.finrank_matrix] using hl.fintype_card_le_finrank

lemma maximal (ht : Windows n t) : ∃ m,∃ a b : Fin m → W, IsUnit (arr t a b) ∧
    ∀ u v : Fin m ⊕ Unit → W, (arr t u v).det = 0 := by
  classical
  let P := fun d : ℕ => ∃ a b : Fin d → W, IsUnit (arr t a b)
  have h0 : P 0 := by
    refine ⟨fun _ => 1,fun _ => 1,?_⟩
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_isEmpty]
    exact isUnit_one
  let m := Nat.findGreatest P (n*n)
  obtain ⟨a,b,h⟩ := Nat.findGreatest_spec (Nat.zero_le _) h0 (n:=n*n)
  refine ⟨m,a,b,h,?_⟩
  intro u v
  by_contra hn
  let e := Fintype.equivFin (Fin m ⊕ Unit)
  have hm := ht.bound u v ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  apply Nat.findGreatest_is_greatest (P:=P) (by simp [m]) hm
  refine ⟨u ∘ e.symm,v ∘ e.symm,?_⟩
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  change ((arr t u v).submatrix e.symm e.symm).det ≠ 0
  rwa [Matrix.det_submatrix_equiv_self]


lemma interp (ht : Windows n t) : ∃ m,∃ a b : Fin m → W,∃ c : Mat k m,
    ∀ x y, t (x*y) = ∑ j, (∑ i, t (x*b i) * c i j) * t (a j*y) := by
  classical
  obtain ⟨m,a,b,ha,hmax⟩ := maximal ht
  let A := arr t a b
  letI : Invertible A := ha.invertible
  refine ⟨m,a,b,A⁻¹,fun x y => ?_⟩
  let B : Matrix (Fin m) Unit k := Matrix.of fun j _ => t (a j * y)
  let C : Matrix Unit (Fin m) k := Matrix.of fun _ i => t (x * b i)
  let D : Matrix Unit Unit k := Matrix.of fun _ _ => t (x * y)
  have e : Matrix.fromBlocks A B C D = arr t (Sum.elim a (fun _ => x)) (Sum.elim b (fun _ => y)) := by
    ext i j;cases i <;> cases j <;> rfl
  have he : (Matrix.fromBlocks A B C D).det = 0 := e.symm ▸ hmax _ _
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,Matrix.det_unique (D - C * A⁻¹ * B),Matrix.sub_apply] at he
  have h := sub_eq_zero.mp (((Matrix.isUnit_iff_isUnit_det _).mp ha).mul_right_eq_zero.mp he)
  simpa only [B,C,D,Matrix.mul_apply,Matrix.of_apply] using h

end Window


section Global
variable {U W : Type} [Group W] [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [CompactSpace U]

lemma translates {V : Set U} (hv : IsOpen V) (hn : V.Nonempty) :
    ∃ F : Finset U,∀ x : U,∃ a ∈ F,∃ b ∈ V,x=a*b := by
  obtain ⟨v,hv'⟩ := hn
  let P (a : U) := (fun x => a⁻¹*x) ⁻¹' V
  have hp : ∀ a, IsOpen (P a) :=
    fun a => hv.preimage (continuous_const.mul continuous_id)
  have he : univ ⊆ ⋃ a, P a := by
    intro x _
    apply mem_iUnion.mpr
    refine ⟨x*v⁻¹,?_⟩
    change (x*v⁻¹)⁻¹*x ∈ V
    simpa [mul_assoc] using hv'
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover P hp he
  refine ⟨s,fun x => ?_⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hs (mem_univ x))
  exact ⟨a,(mem_iUnion.mp ha).choose,a⁻¹*x,(mem_iUnion.mp ha).choose_spec,(mul_inv_cancel_left a x).symm⟩

variable {k : Type} [Field k] {m : ℕ} {t : W → k} {a b : Fin m → W} {c : Mat k m}
def sample (t : W → k) (a b : Fin m → W) (x : W) (i : Option (Fin m) × Option (Fin m)) :=
  t (i.1.elim 1 a * x * i.2.elim 1 b)

lemma sample_mul {K : Type} [Field K] [Algebra K k] {A : IntermediateField K k}
    (hc : ∀ i j,c i j ∈ A)
    (ht : ∀ x y, t (x*y) = ∑ j, (∑ i, t (x*b i) * c i j) * t (a j*y))
    {x y : W} (hx : ∀ i, sample t a b x i ∈ A) (hy : ∀ i,sample t a b y i ∈ A) :
    ∀ i,sample t a b (x*y) i ∈ A := by
  rintro ⟨u,v⟩
  change t (u.elim 1 a * (x*y) * v.elim 1 b) ∈ A
  rw [←mul_assoc,mul_assoc _ y,ht]
  refine A.sum_mem fun j _ => A.mul_mem (A.sum_mem fun i _ =>
    A.mul_mem (hx (u,some i)) (hc i j)) ?_
  rw [←mul_assoc]
  exact hy (some j,v)

lemma generated {H : Subgroup W} {S : Finset W}
    (hg : Subgroup.closure ((H : Set W) ∪ (S : Set W)) = ⊤)
    (p : W → Prop) (mul : ∀ x y,p x → p y → p (x*y))
    (hh : ∀ x ∈ H,p x) (hs : ∀ x ∈ S,p x ∧ p x⁻¹) : ∀ x,p x := by
  intro x
  have hx : x ∈ Subgroup.closure ((H:Set W) ∪ (S:Set W)) := by rw [hg];trivial
  induction hx using Subgroup.closure_induction_left with
  | one => exact hh _ H.one_mem
  | mul_left a ha b _ ih =>
    exact mul _ _ (ha.elim (hh a) (fun h => (hs _ h).1)) ih
  | inv_mul_cancel a ha b _ ih =>
    exact mul _ _ (ha.elim (fun h => hh _ (H.inv_mem h)) (fun h => (hs _ h).2)) ih

end Global


end
end WT
open WT

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4WeilTraceCoefficientDescent : (by
  classical
  exact
    ∀ (l n:ℕ) [Fact l.Prime] (k:Type) [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] (W:Type) [Group W] [TopologicalSpace W]
      [IsTopologicalGroup W] (H:Subgroup W) [H.Normal] (S:Finset W) (t:W → k),
    IsCompact (H:Set W) → Subgroup.closure ((H:Set W) ∪ (S:Set W)) = ⊤ →
    (∀ a:W, ContinuousOn (fun x => t (x*a)) (H:Set W)) →
    (∀ m:ℕ, ∀ y:Fin m → W, ∃ A:Fin m → Matrix (Fin n) (Fin n) k,
      ∀ i j, Matrix.trace (A i * A j) = t (y i * y j)) →
    ∃ B:Subalgebra (Padic l) k, FiniteDimensional (Padic l) B ∧ ∀ g, t g ∈ B) := by
  classical
  intro l n pl k ik ia ih W iw it ig H hn S t hH hg hc hw
  have h : Windows n t := hw
  obtain ⟨m,a,b,c,hc'⟩ := interp h
  let I := Option (Fin m) × Option (Fin m)
  let F (x : W) (i : I) := sample t a b x i
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hF : Continuous fun x : H => F x.val := by
    apply continuous_pi
    rintro ⟨u,v⟩
    have he : (fun x : H => F x.val (u,v)) =
        (fun x : H => t (x.val * (v.elim 1 b * u.elim 1 a))) := by
      funext x
      change t (u.elim 1 a * x.val * v.elim 1 b) = _
      rw [mul_assoc,h.cyc,mul_assoc]
    rw [he]
    exact continuousOn_iff_continuous_restrict.mp (hc _)
  obtain ⟨s,V,hv,hv',hf⟩ := local_range (Padic l) _ hF
  obtain ⟨T,hT⟩ := translates hv hv'
  let L := T.image (fun z : H => z.val) ∪ S ∪ S.image Inv.inv
  let U := (s : Set k) ∪ Set.range (fun ij : Fin m × Fin m => c ij.1 ij.2) ∪
    Set.range (fun z : (↥L × I) => F z.1.val z.2)
  have hU : U.Finite :=
    (s.finite_toSet.union (Set.finite_range _)).union (Set.finite_range _)
  let A := IntermediateField.adjoin (Padic l) U
  haveI := hU.fintype
  haveI hA : FiniteDimensional (Padic l) A :=
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have hu : U ⊆ (A : Set k) := IntermediateField.subset_adjoin _ _
  let P := fun x : W => ∀ i,F x i ∈ A
  have hL : ∀ x ∈ L,P x := fun x hx i => hu (Or.inr ⟨(⟨x,hx⟩,i),rfl⟩)
  have hmul : ∀ x y,P x → P y → P (x*y) := fun _ _ => sample_mul
    (A:=A) (fun i j => hu (Or.inl (Or.inr ⟨(i,j),rfl⟩))) hc'
  have hAll : ∀ x, P x := by
    apply generated hg P hmul
    · intro x hx
      obtain ⟨r,hr,z,hz,e⟩ := hT ⟨x,hx⟩
      have ex : x = r.val*z.val := congrArg Subtype.val e
      rw [ex]
      apply hmul
      · apply hL; simp only [L,Finset.mem_union]
        exact Or.inl (Or.inl (Finset.mem_image_of_mem _ hr))
      intro i
      exact IntermediateField.adjoin.mono (Padic l) _ U
        (fun y hy => Or.inl (Or.inl hy)) (hf _ hz i)
    · intro x hx
      constructor <;> apply hL <;> simp only [L,Finset.mem_union]
      · exact Or.inl (Or.inr hx)
      exact Or.inr (Finset.mem_image_of_mem _ hx)
  refine ⟨A.toSubalgebra,hA,fun x => ?_⟩
  change t x ∈ A
  simpa [F,sample] using hAll x (none,none)
