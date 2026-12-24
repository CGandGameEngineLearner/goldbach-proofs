import Conjectures.Goldbach.DswStepGammaProgression.GPLocalCohomology
import Conjectures.Goldbach.DswStepGammaProgression.GPDimension

/- FreeValues -/
section
noncomputable section
open Finset Equiv GpFruit.Rank GpFruit.Thin.Ordered GpFruit.Thin.Ordered.Model
open scoped Classical
namespace GammaProg.Full
variable {K B A J : Type} [Field K] [Fintype B] [Fintype A] [Fintype J]
variable {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B} {β : J → K}

open RH.Toric
def General (a : B → K) (s : B → Kˣ) (β : J → K) :=
  ∃ F : Subfield K, (∀ i, a i ∈ F) ∧ (∀ i, (s i : K) ∈ F) ∧
    AlgebraicIndependent F (fun j => (β j : K))

omit [Fintype B] in
lemma many {L : Type} [Field L] [Algebra K L] (h : General a s β) (x : A → L)
    (hx : ∀ j, algebraMap K L (β j : K) =
      ∏ i, algebraMap K L (scale s (ι j) : K) * (x i - algebraMap K L (node a (ι j)))) :
    Fintype.card J ≤ Fintype.card (Set.range x) := by
  obtain ⟨F,ha,hs,hβ⟩ := h
  let φ := IsScalarTower.toAlgHom F K L
  have hu := hβ.map' (f:=φ) φ.injective
  apply (Cost.values (k:=F) (fun i : Set.range x => i.val)).lower hu
  intro W _ hw j
  change algebraMap K L (β j : K) ∈ W
  rw [hx]
  have hmem (z : K) (hz : z ∈ F) : algebraMap K L z ∈ W := by
    rw [show algebraMap K L z = algebraMap F L ⟨z,hz⟩ from (φ.commutes ⟨z,hz⟩)]
    exact W.algebraMap_mem _
  refine W.prod_mem fun i _ => W.mul_mem (hmem _ ?_) (W.sub_mem (hw ⟨x i,i,rfl⟩) (hmem _ ?_))
  · cases ι j with
    | none => exact F.one_mem
    | some l => exact hs l
  cases ι j with
  | none => exact F.zero_mem
  | some l => exact ha l

def Clear (a : B → K) (s : B → Kˣ) (β : J → K) := General a s β ∨ β = 0

lemma distinct {L : Type} [Field L] [Algebra K L] (ha : Line.Nodes a)
    (h : Clear a s β) (x : A → L)
    (hx : ∀ j, algebraMap K L (β j) =
      ∏ i, algebraMap K L (scale s (ι j) : K) * (x i - algebraMap K L (node a (ι j)))) :
    Fintype.card J ≤ Fintype.card (Set.range x) := by
  rcases h with h|rfl
  · exact many h x hx
  have hr (j : J) : algebraMap K L (node a (ι j)) ∈ Set.range x := by
    have hg := hx j
    rw [Pi.zero_apply,map_zero,eq_comm,Finset.prod_eq_zero_iff] at hg
    obtain ⟨i,_,hi⟩ := hg
    have hn := (map_ne_zero_iff _ (algebraMap K L).injective).mpr (scale s (ι j)).ne_zero
    exact ⟨i,sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hn)⟩
  refine Fintype.card_le_of_injective (fun j => (⟨_,hr j⟩ : Set.range x)) ?_
  intro i j hij
  have he : algebraMap K L (node a (ι i)) = algebraMap K L (node a (ι j)) :=
    congrArg Subtype.val hij
  exact GardenMap.node_inj a ι ha ((algebraMap K L).injective he)

lemma large_minor {L : Type} [Field L] (x : A → L) (m : ℕ)
    (h : m ≤ Fintype.card (Set.range x)) :
    ∃ u : Fin m → A, (Matrix.vandermonde (fun j => x (u j))).det ≠ 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Set.range x) by rw [Fintype.card_fin];exact h)
  refine ⟨Set.rangeSplitting x ∘ e, Matrix.det_vandermonde_ne_zero_iff.mpr ?_⟩
  intro i j he
  apply e.injective
  apply Subtype.ext
  simpa [Function.comp_apply,Set.apply_rangeSplitting] using he

variable {R : Type} [CommRing R] [Algebra K R] [Algebra (Param B K) R]
    [IsScalarTower K (Param B K) R]

omit [Fintype A] in
lemma det_zero (ha : Line.Nodes a) (P : A → Point a R)
    (hv : ∃ j : Option B, IsUnit (parameter K R j))
    (u : Fin (Fintype.card B + 1) → A) :
    (Matrix.vandermonde (fun j => (P (u j)).x)).det = 0 := by
  have h := GpFruit.Garden.minor_mem a ha (parameter K R) hv (fun i => (P i).x) u
  have he : Ideal.span (Set.range (fun i => factor a (P i).x)) ≤ (⊥ : Ideal R) := by
    rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_bot.mpr (P i).root
  exact Ideal.mem_bot.mp (he h)

lemma columns_generate (h : Clear a s β) (ha : Line.Nodes a) (P : A → Point a R)
    (hj : Fintype.card J = Fintype.card B+1)
    (hv : ∃ j : Option B, IsUnit (parameter K R j)) :
    Ideal.span (Set.range (columnEq P s ι β)) = ⊤ := by
  by_contra hbad
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ hbad
  let _ : M.IsMaximal := hM
  let L := R ⧸ M
  let _ : Field L := Ideal.Quotient.field M
  let x (i : A) : L := Ideal.Quotient.mk M (P i).x
  have hx (j) : algebraMap K L (β j : K) =
      ∏ i, algebraMap K L (scale s (ι j) : K) * (x i - algebraMap K L (node a (ι j))) := by
    have he := (Ideal.Quotient.eq_zero_iff_mem (I:=M)).mpr (hle
      (Ideal.subset_span (show columnEq P s ι β j ∈ Set.range (columnEq P s ι β) from ⟨j,rfl⟩)))
    simp only [columnEq,Point.L,map_sub,map_prod,map_mul,Ideal.Quotient.mk_algebraMap] at he
    exact (sub_eq_zero.mp he).symm
  have hh := distinct ha h x hx
  rw [hj] at hh
  obtain ⟨u,hu⟩ := large_minor x _ hh
  apply hu
  have he := congrArg (Ideal.Quotient.mk M) (det_zero ha P hv u)
  simpa only [x,Matrix.det_vandermonde,map_prod,map_sub,map_zero] using he
end Full
end GammaProg
end
end

/- FreePatches -/
section
noncomputable section
open Finset Equiv GpFruit.Rank GpFruit.Thin.Ordered GpFruit.Thin.Ordered.Model
open scoped Classical
namespace GammaProg.Full
variable {K B A J : Type} [Field K] [Fintype B] [Fintype A] [Fintype J]
variable {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B} {β : J → K}

open FilteredRows
variable [LinearOrder J] [LinearOrder (Option B)]

lemma fill {R : Type} [CommRing R] (f : J → R) (hf : Ideal.span (Set.range f) = ⊤)
    {t : ℕ} {x : Cube J R} (hx : Only t x) (hd : Faces.koszul R f x = 0) :
    ∃ y : Cube J R, Only (t+1) y ∧ Faces.koszul R f y = x := by
  let L : R →ₗ[R] Cube J R := LinearMap.id.smulRight x
  let T := (LinearMap.range (Faces.koszul R f)).comap L
  have he : Ideal.span (Set.range f) ≤ T := by
    rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    refine ⟨Faces.create R j x,?_⟩
    simpa [hd,L] using Faces.koszul_homotopy R f j x
  obtain ⟨y,hy⟩ := (show L 1 ∈ (Faces.koszul R f).range from
    he (show (1:R) ∈ Ideal.span (Set.range f) by rw [hf];exact Submodule.mem_top))
  have hu : L 1 = x := by simp [L]
  refine ⟨project (t+1) y,project_only _ _,?_⟩
  rw [project_boundary,hy,hu]
  funext M
  by_cases h : M.card = t
  · exact ite_eq_left h
  exact (ite_eq_right h).trans (hx M h).symm

section
variable {V : Finset (Option B) → Type} [∀ M, AddCommGroup (V M)] [∀ M, Module K (V M)]

def zeroArrow (C : LocalComplex K V) : C.Arrow C where
  f _ := 0
  natural _ _ := by simp
  keep _ _ _ _ := by simp
  comm _ _ := by simp

theorem positive (C : LocalComplex K V)
    (hh : ∀ M : Finset (Option B), M.Nonempty → ∀ t x, x ∈ C.cells t M →
      C.d M x = 0 → ∃ y ∈ C.cells (t+1) M, C.d M y = x) :
    C.grid.Positive := by
  let F := zeroArrow C
  have hl : F.Lifts := by
    intro M hm t x hx hd y hy he
    obtain ⟨u,hu,hu'⟩ := hh M hm t _ hx hd
    obtain ⟨v,hv,hv'⟩ := hh M hm (t+1) _ hy he
    refine ⟨u,hu,-v,(C.cells _ _).neg_mem hv,hu',?_⟩
    rw [map_neg,hv',add_neg_cancel]
    rfl
  intro j _ x hx hd
  have h0 : C.grid.On (j+1) (0 : ℕ → _) := fun _ => zero_mem _
  have he : C.grid.total 0 = F.link.send x := by
    rw [map_zero]
    rfl
  obtain ⟨u,hu,hu',_⟩ := F.link.lift (F.local_of_faces hl) hx hd h0 he
  exact ⟨u,hu,hu'⟩
end

theorem chart_exact (A : Type) [Fintype A] (ha : Line.Nodes a) (h : Clear a s β)
    (ι : J ↪ Option B) (hj : Fintype.card J = Fintype.card B+1) :
    (Patch.full K A a ha s ι β).grid.TotalExact := by
  apply Grid.Positive.sections
  apply positive
  intro M hm t x hx hd
  have he := columns_generate (ι:=ι) h ha (Patch.data K M A a ha) hj
    (Patch.parameter_unit K M A a hm)
  obtain ⟨y,hy,hy'⟩ := fill _ he (x:=x) (t:=t) hx.1 hd
  exact ⟨y,⟨hy,fun _ => Submodule.mem_top⟩,hy'⟩
end Full
end GammaProg
end
end

/- FullDescent -/
section
-- Extend the filtered row comparison and descent of DswStepPerturbedSawinSum
-- Comparison and LocalCohomology by @xiao-qiu-qiu 10423e4295 to every column.
noncomputable section
namespace GpFruit.Thin.Ordered

variable {K X Y Z W : Type*} [CommRing K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W]
    {C : Grid K X} {B : Grid K Y} {T : Grid K Z} {A : Grid K W}

namespace Grid
theorem edge_positive {t b : ℕ} {x : X} (hp : 0 < t) (hw : C.Width b)
    (hm : ∀ a i, t+2 ≤ a → a ≤ b → i+2 < b → C.Vertical a i)
    (hb : C.TotalBoundary t x) : C.RowBoundary t x := by
  have hv (i : ℕ) : C.Vertical (t+1+i+1) (0+i) := by
    by_cases hi : t+1+i+1 ≤ b
    · exact hm _ _ (by omega) hi (by omega)
    · intro z hz _
      have h := hw _ _ (show b < t+1+i+1 by omega) z hz
      exact ⟨0,zero_mem _,(map_zero _).trans h.symm⟩
  obtain ⟨y,hy,h0⟩ := hb
  obtain ⟨z,hz,_⟩ := C.descend (r := b) hy hv
    (fun i hi => hw _ _ (show b < t+1+i by omega) _ (hy.1 i))
  refine ⟨y 0 - C.D (z 0), (C.cell _ _).sub_mem (hy.1 0)
    (C.down _ _ _ (hz.1 0)), hz.2.2, ?_⟩
  rw [map_sub,C.square,sub_zero,h0]

end Grid

end GpFruit.Thin.Ordered
end
section
open Finset GpFruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace GpFruit.Thin.Ordered.Model

variable {A B J K S R : Type} [Fintype B] [Field K] [CommRing R]
    [Algebra K R] [Algebra (Param B K) R] {a : B → K}

variable [Fintype A] (P : A → Point a R) (S : Type) [CommRing S] [Algebra S R]
variable (ι : J ↪ Option B) (v : Option B → S)
variable (s : B → Kˣ)
variable [Algebra K S] [IsScalarTower K S R]
variable (β : J → K)
open FilteredRows

variable [Fintype J] [LinearOrder J]
theorem all_chart_lift (hj : Fintype.card J = Fintype.card B+1)
    (hv : ∀ j, algebraMap S R (v j) = parameter K R j)
    (hc : ∃ c, IsUnit (v c))
    (hs : Function.Surjective (aeval (R := S) (fun i => (P i).x)))
    {t : ℤ} {k : ℕ} {x y : Cube J R} (hx : x ∈ At (rows P S) t)
    (hy : Only (k+1) y) (hd : Faces.koszul R (columnEq P s ι β) y = x) :
    ∃ u z : Cube J R, Only (k+1) u ∧ Only (k+2) z ∧ u ∈ At (rows P S) (t+1) ∧
      Faces.koszul R (columnEq P s ι β) u = x ∧
      u = y + Faces.koszul R (columnEq P s ι β) z := by
  obtain ⟨c,hc⟩ := hc
  have hi : Function.Surjective ι := (Fintype.bijective_iff_injective_and_card ι).mpr
    ⟨ι.injective,by rw [Fintype.card_option,hj]⟩ |>.2
  obtain ⟨i,rfl⟩ := hi c
  have hp : Ideal.span (Set.range (parameters S ι v)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show v (ι i) ∈ Set.range (parameters S ι v) from ⟨some i,rfl⟩)) hc
  exact FilteredRows.compare (rows P S) (columnEq P s ι β) (rows_anti P S)
    (rows_exhaust P S hs) _ hp (Fintype.card A) (multiplier P ι s)
    (fun i => algebraMap K S (β i : K)) (rows_raise P S ι s)
    (multiplier_none P S ι v s hv) (multiplier_some P S ι v s β hv) hx hy hd

end GpFruit.Thin.Ordered.Model
end
end
section
open Finset GpFruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace GpFruit.Thin.Ordered.Model

open FilteredRows

variable {B I J A K : Type} [Fintype B] [Field K] [LinearOrder (Option B)]

namespace Patch

variable (K : Type) [Field K] (A : Type) (a : B → K) (ha : Line.Nodes a)
    {M N L : Finset (Option B)}
variable [Fintype A]
variable (s : B → Kˣ) (ι : J ↪ Option B) (β : J → K)
variable [Fintype J] [LinearOrder J]
theorem compare_all (ε : ℕ) (hj : Fintype.card J = Fintype.card B+1) :
    ((layers K A a ha s ι β ε).inclusion (compatible K A a ha s ι β)).link.Local := by
  apply Rings.Layers.comparison
  intro M hm t x hx y hy hd
  obtain ⟨c,hc⟩ := hm
  have hv (j : Option B) :
      algebraMap (Base K M) (ring K M A a) (parameter K (Base K M) j) =
        parameter K (ring K M A a) j :=
    (IsScalarTower.algebraMap_apply (Param B K) (Base K M) (ring K M A a) (X j)).symm
  have hM : ∃ i : Option B, IsUnit (parameter K (Base K M) i) :=
    ⟨c,invert K M _ hc⟩
  obtain ⟨u,z,hu,hz,hm',hu',hz'⟩ := all_chart_lift (data K M A a ha) (Base K M) ι
    (parameter K (Base K M)) s β hj hv hM (Affine.generated A a (Base K M) ha)
    (t := (ε : ℤ) + t) (x := x) (y := y) (mem_at.mpr hx) hy hd
  refine ⟨u,z,hu,hz,?_,hu',hz'⟩
  intro N
  change u N ∈ rows (data K M A a ha) (Base K M) ((ε : ℤ) + (↑(t+1) : ℤ))
  rw [Nat.cast_succ,← add_assoc]
  exact mem_at.mp hm' N

end Patch
end GpFruit.Thin.Ordered.Model
end
end
section
open Finset GpFruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace GpFruit.Thin.Ordered.Model.Patch

open FilteredRows

variable {B J : Type} [Fintype B] [LinearOrder (Option B)]
    [Fintype J] [LinearOrder J] (K : Type) [Field K] (A : Type) [Fintype A]
    (a : B → K) (ha : Line.Nodes a) (s : B → Kˣ) (ι : J ↪ Option B)
    (β : J → K) (E : ℕ → Finset B)
theorem vertical_all (hE : Valid E) (hb : 1 ≤ Fintype.card B) (hj : Fintype.card J = Fintype.card B+1)
    (ε : ℕ) (hε : ε = 0) (t i : ℕ) (ht : 0 < t) (ht' : t ≤ Fintype.card J)
    (hi : i+2 < Fintype.card J) :
    (bounded K A a ha s ι β ε).grid.Vertical t i := by
  let F := frame K A a ha E s ι β hE hb ε t (by omega) (by omega)
  exact F.vertical i (by rw [Fintype.card_option]; omega)
theorem return_all (hE : Valid E) (hj : Fintype.card J = Fintype.card B+1)
    {D : Arrows E K J} (hc : Correct E a s ι D)
    {ε k h : ℕ} (hε : ε = 0) (hk : k ≤ Fintype.card B) (hb₁ : 1 ≤ Fintype.card B)
    {x : Chain E A J K ε (k+1)} (hx : Level E ε h (k+1) x)
    (hr : (bounded K A a ha s ι β ε).grid.RowBoundary (k+1)
      (evaluate K A a ha E ε (k+1) x)) :
    ∃ y, Level E ε h (k+2) y ∧ boundary E D β ε (k+1) y = x := by
  obtain ⟨u,hu,hv,hd⟩ := hr
  have hb : 1 ≤ Fintype.card B := by omega
  let P := data K {none} A a ha
  have hinj : Function.Injective (ordered P E (ε+(k+1))) :=
    ordered_injective E P ha hE hb (universal K {none} A a ha) (ε+k) (by omega)
  have h0 : Faces.koszul (ring K {none} A a) (columnEq P s ι β) (u {none}) =
      Model.image P E ε (k+1) x := by
    have he := congrFun hd {none}
    change (bounded K A a ha s ι β ε).horizontal u {none} = _ at he
    rw [LocalComplex.horiz,Diagram.orient,card_singleton,show (-1 : K)^(1+1) = 1 by ring,
      one_smul,singleton] at he
    exact he
  by_cases ht : k+2 ≤ Fintype.card J
  · obtain ⟨y,hy,hy'⟩ := global_sections K A a ha s ι β E hE hb
      (ε := ε) (t := k+2) (by omega) (by omega) hu hv
    apply restore E hc (by omega) hx y hy
    funext n
    apply hinj
    change Model.image P E ε (k+1) (boundary E D β ε (k+1) y) n = _
    rw [boundary_eval P E s ι D β hc _ _ (by omega),hy' none,h0]
    rfl
  · have hz := (layers K A a ha s ι β ε).width (compatible K A a ha s ι β)
      _ _ (show Fintype.card J < k+2 by omega) u hu
    rw [hz,Pi.zero_apply,map_zero] at h0
    have hx0 : x = 0 := by
      funext n
      apply hinj
      rw [Pi.zero_apply,map_zero]
      exact (congrFun h0 n).symm
    exact ⟨0,⟨fun _ _ => rfl,fun _ _ h => False.elim (h rfl)⟩,(map_zero _).trans hx0.symm⟩

theorem from_all (hE : Valid E) (hj : Fintype.card J = Fintype.card B+1)
    {D : Arrows E K J} (hc : Correct E a s ι D)
    {ε k h : ℕ} (hε : ε = 0) (hk : k ≤ Fintype.card B) (hb₁ : 1 ≤ Fintype.card B)
    {x : Chain E A J K ε (k+1)} (hx : Level E ε h (k+1) x)
    (hz : Cycle E D β ε k x)
    (hf : (full K A a ha s ι β).grid.TotalBoundary (k+1)
      (evaluate K A a ha E ε (k+1) x)) :
    ∃ y, Level E ε h (k+2) y ∧ boundary E D β ε (k+1) y = x := by
  have hu := evaluated K A a ha s ι β E hx.1 hE (by omega)
  have hd := horizontal_cycle K A a ha s ι β E hc hz (by omega)
  have hv := closed K A a ha s ι β E _ _ x
  let L := layers K A a ha s ι β ε
  have ht := L.return_boundary (compatible K A a ha s ι β)
    (compare_all K A a ha s ι β ε hj) hu hd hv hf
  apply return_all K A a ha s ι β E hE hj hc hε hk hb₁ hx
  exact Grid.edge_positive (by omega) (L.width (compatible K A a ha s ι β))
    (fun t i h1 h2 h3 => vertical_all K A a ha s ι β E hE (by omega) hj ε hε t i (by omega) h2 h3)
    ht

end GpFruit.Thin.Ordered.Model.Patch
end
end

noncomputable section
open Finset Equiv GpFruit.Rank GpFruit.Thin.Ordered GpFruit.Thin.Ordered.Model
open scoped Classical
namespace GammaProg.Full
variable {K B A J : Type} [Field K] [Fintype B] [Fintype A] [Fintype J]
variable {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B} {β : J → K}

variable [LinearOrder J] [LinearOrder (Option B)] {E : ℕ → Finset B}

def ExactAll (E : ℕ → Finset B) (D : Arrows E K J) (β : J → K)
    (A : Type) [Fintype A] (h : ℕ) : Prop :=
  ∀ k < Fintype.card J, ∀ x : Chain E A J K 0 (k+1), Level E 0 h (k+1) x →
    Cycle E D β 0 k x → ∃ y, Level E 0 h (k+2) y ∧ boundary E D β 0 (k+1) y = x

theorem exact_all (A : Type) [Fintype A] (ha : Line.Nodes a) (h : Clear a s β)
    (hj : Fintype.card J = Fintype.card B+1) (hb : 1 ≤ Fintype.card B)
    (hE : Valid E) {D : Arrows E K J} (hc : Correct E a s ι D) (u : ℕ) :
    ExactAll E D β A u := by
  intro k hk x hx hz
  apply Patch.from_all K A a ha s ι β E hE hj hc rfl (by omega) hb hx hz
  apply chart_exact A ha h ι hj _ (by omega)
  · have hm := Patch.evaluated K A a ha s ι β E hx.1 hE (by omega)
    exact ⟨hm.1,fun M => ⟨(hm.2 M).1,fun _ => Submodule.mem_top⟩⟩
  · exact Patch.horizontal_cycle K A a ha s ι β E hc hz (by omega)
  · exact Patch.closed K A a ha s ι β E _ _ x
end Full
end GammaProg
end
end

/- FullComplex -/
section
-- Full column version of Dictionary by @xiao-qiu-qiu, DswStepPerturbedSawinSum 10423e4295.

section
open Finset GpFruit.Thin.Ordered GpFruit.Rank.Tate MvPolynomial
open scoped Classical
noncomputable section
namespace GpFruit.Word.Column

variable {A B J K : Type} [Fintype A] [Fintype B] [Field K] [Fintype J] [LinearOrder J]
    {E : ℕ → Finset B} {D : Model.Arrows E K J} {ε h : ℕ}
    {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B}

private lemma grouped {L : Type} (x : (L × Rank.Line.Mon B) →₀ K)
    (w : L) (v : Rank.Line.Mon B) :
    (Model.group B K L x w).coeff v = x (w,v) :=
  congrArg (fun u : Rank.Line.Mon B →₀ K => u v)
    ((basisMonomials (Option B) K).repr.apply_symm_apply (x.curry w))

private lemma tensor_term {t : ℕ} (u : Model.Image E K t)
    (hu : ∀ i, Model.Pure (Model.offset E t) (Model.offset E (t+1) i) (u i))
    (w : A → Model.Letter E (t+1)) (v : Rank.Line.Mon B) (z : A → Model.Letter E t)
    (I : Finset A) (m : Rank.Line.Mon B)
    (hm : (monomial v 1 * ∏ i ∈ I, Model.group B K _ (u (w i)) (z i)).coeff m ≠ 0) :
    (∑ i ∈ I, Model.offset E t (z i)) + m.degree =
      (∑ i ∈ I, Model.offset E (t+1) (w i)) + v.degree := by
  induction I using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty,mul_one,coeff_monomial] at hm
    have he : v = m := by by_contra hn; exact hm (ite_eq_right hn)
    rw [he,sum_empty,sum_empty]
  | @insert i I hi ih =>
    rw [prod_insert hi,mul_left_comm,coeff_mul] at hm
    obtain ⟨⟨m₁,m₂⟩,hpair,hn⟩ := exists_ne_zero_of_sum_ne_zero hm
    have he : m₁ + m₂ = m := mem_antidiagonal.mp hpair
    have h₁ := left_ne_zero_of_mul hn
    rw [grouped] at h₁
    have hz : Model.offset E t (z i) + m₁.degree = Model.offset E (t+1) (w i) :=
      hu (w i) _ h₁
    have hs := ih m₂ (right_ne_zero_of_mul hn)
    rw [sum_insert hi,sum_insert hi,← he,map_add]
    omega

private lemma lift_pure {t : ℕ} (u : Model.Image E K t)
    (hu : ∀ i, Model.Pure (Model.offset E t) (Model.offset E (t+1) i) (u i))
    {x : Model.Dict E A K (t+1)} (hx : Model.Pure (Model.weight E (t+1)) h x) :
    Model.Pure (Model.weight E t) h (Model.lift E A t u x) := by
  rintro ⟨z,m⟩ hm
  have he : x = ∑ i ∈ x.support, Finsupp.single i (x i) := (Finsupp.sum_single x).symm
  rw [he,map_sum,Finsupp.finsetSum_apply] at hm
  obtain ⟨⟨w,v⟩,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero hm
  have hs : Finsupp.single (w,v) (x (w,v)) = x (w,v) • unitVec K (w,v) := by
    rw [unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [hs,map_smul,Finsupp.smul_apply,smul_eq_mul] at hn
  have hz := right_ne_zero_of_mul hn
  rw [← grouped,Model.lift_unit] at hz
  exact (tensor_term u hu w v z univ m hz).trans (hx (w,v) (Finsupp.mem_support_iff.mp hi))

omit [Fintype J] [LinearOrder J] in
private lemma edge_level (hc : Model.Correct E a s ι D) (β : J → K)
    {t : ℕ} (ht : t ≤ Fintype.card B) (i : J)
    {x : Model.Dict E A K (t+1)} (hx : Model.Pure (Model.weight E (t+1)) h x) :
    Model.Pure (Model.weight E t) h (Model.edge E D β A t i x) := by
  intro z hz
  by_cases hu : Model.lift E A t (D.unit t) x z = 0
  · refine lift_pure (D.column t i) (fun l => ((hc t ht).2 i l).1) hx z fun hf => hz ?_
    rw [Model.edge,LinearMap.sub_apply,LinearMap.smul_apply,Finsupp.sub_apply,
      Finsupp.smul_apply,hu,hf,smul_zero,sub_zero]
  exact lift_pure (D.unit t) (fun l => ((hc t ht).1 l).1) hx z hu

/-- The zero chain above the top removes any degree requirement on later arrows. -/
theorem preserves_full (A : Type) [Fintype A] (β : J → K) (h : ℕ)
    (hj : Fintype.card J = Fintype.card B+1) (ha : ε = 0) (hc : Model.Correct E a s ι D) :
    Preserves E D β A ε h := by
  intro t x hx
  constructor
  · intro M hm
    rw [Model.boundary_apply]
    refine sum_eq_zero fun i hi => ?_
    have hn : (insert i M).card ≠ t+1 := by
      rw [card_insert_of_notMem (mem_sdiff.mp hi).2]
      exact fun he => hm (Nat.succ.inj he)
    rw [hx.1 _ hn,map_zero,smul_zero]
  intro M
  by_cases ht : t < Fintype.card J
  · intro z hz
    rw [Model.boundary_apply,Finsupp.finsetSum_apply] at hz
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hz
    rw [Finsupp.smul_apply,smul_eq_mul] at hi
    exact edge_level hc β (t := ε+t) (by omega) i (hx.2 (insert i M)) z
      (right_ne_zero_of_mul hi)
  rw [Model.top_zero E hx (by omega),map_zero]
  exact fun _ hn => (hn rfl).elim

end GpFruit.Word.Column
end
end

noncomputable section
open Finset Equiv Module GpFruit.Thin.Ordered GpFruit
open scoped Classical
namespace GammaProg.Full
open GpFruit.Word.Column GpFruit.Word.Slots
variable {A B J K : Type} [Fintype A] [Fintype B] [Field K] [Fintype J] [LinearOrder J]
  {E : ℕ → Finset B} {D : Model.Arrows E K J} {h t d k r : ℕ} {β : J → K}
  {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B}

lemma square_above (hb : 1 ≤ Fintype.card B) (hE : Model.Valid E)
    (ha : Rank.Line.Nodes a) (hc : Model.Correct E a s ι D)
    (hj : Fintype.card J = Fintype.card B+1)
    (ht : 0 < t) (x : Model.Chain E A J K 0 (t+2)) (hx : Model.Level E 0 h (t+2) x) :
    Model.Cycle E D β 0 t (Model.boundary E D β 0 (t+1) x) := by
  let P := Model.Patch.data K {none} A a ha
  have h0 : Model.boundary E D β 0 t (Model.boundary E D β 0 (t+1) x) = 0 := by
    by_cases hu : Fintype.card J < t+2
    · rw [Model.top_zero E hx hu,map_zero,map_zero]
    have hinj : Function.Injective (Model.ordered P E (0+t)) := by
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      exact Model.ordered_injective E P ha hE hb
        (Model.Patch.universal K {none} A a ha) (0+v) (by omega)
    have he := Model.boundary_eval P E s ι D β hc 0 t (by omega)
      (Model.boundary E D β 0 (t+1) x)
    rw [Model.boundary_eval P E s ι D β hc 0 (t+1) (by omega),Faces.koszul_square] at he
    funext M
    apply hinj
    rw [Pi.zero_apply,map_zero]
    exact congrFun he M
  intro M
  rw [h0,Pi.zero_apply]
  cases t with
  | zero => omega
  | succ t => rfl

variable (e : A ≃ Fin d ⊕ Fin k) (H : Preserves E D β A 0 h)

theorem all_top : f e H (Fintype.card J) = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := representatives E e z
  have hx : x = 0 := Subtype.ext (Model.top_zero E (level E x) (by omega))
  rw [hx,map_zero,map_zero,LinearMap.zero_apply]

lemma image_le (hb : 1 ≤ Fintype.card B) (hE : Model.Valid E)
    (ha : Rank.Line.Nodes a) (hc : Model.Correct E a s ι D)
    (hj : Fintype.card J = Fintype.card B+1) (ht : 0 < t) :
    LinearMap.range (f e H (t+1)) ≤ LinearMap.ker (f e H t) := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨x,rfl⟩ := representatives E e z
  rw [LinearMap.mem_ker,f_classMap,f_zero,← lower_project,lower_apply]
  exact square_above hb hE ha hc hj ht _ (level E _)

variable [LinearOrder A] [CharZero K]

lemma kernel_le (he : ExactAll E D β A h) (ht : t < Fintype.card J) :
    LinearMap.ker (f e H t) ≤ LinearMap.range (f e H (t+1)) := by
  intro z hz
  obtain ⟨x,rfl⟩ := representatives E e z
  rw [LinearMap.mem_ker,f_zero] at hz
  obtain ⟨y,hy,hyx⟩ := he t ht _ (level E _) hz
  refine ⟨classMap E e J K 0 h (t+2) ⟨y,hy⟩,?_⟩
  have hu : lower H (t+1) ⟨y,hy⟩ = project E e J K 0 h (t+1) x := Subtype.ext hyx
  rw [f_classMap,hu,classMap_project]
end Full
end GammaProg
end
end

/- WholeRank -/
section
-- Use the action on positions and layer counts of DswStepPerturbedSawinSum
-- Dictionary and Powers by @xiao-qiu-qiu 10423e4295 with one more face.

noncomputable section
open Finset Equiv Module GpFruit.Thin.Ordered GpFruit
open scoped Classical
namespace GammaProg.Full
open GpFruit.Word.Column GpFruit.Word.Slots
variable {A B J K : Type} [Fintype A] [Fintype B] [Field K] [Fintype J] [LinearOrder J]
  {E : ℕ → Finset B} {D : Model.Arrows E K J} {h t d k r : ℕ} {β : J → K}
  {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B}

open Rank
variable [LinearOrder A] [CharZero K]

section
variable (E : ℕ → Finset B) (e : A ≃ Fin d ⊕ Fin (r-d)) (J K : Type)
    [Fintype J] [Field K] [CharZero K] {C D : Type}

lemma split_count (hj : Fintype.card J = Fintype.card B + 1)
    (t h : ℕ) [Fintype C] [Fintype D]
    (c : Model.Letter E (0+(t+1)) ≃ C ⊕ D)
    (hc : ∀ u, shift (c u) = Model.offset E (0+(t+1)) u)
    (h0 : Fintype.card C = Fintype.card B + 1 - (t+1)) (h1 : Fintype.card D = t) :
    layerTerm r (Fintype.card B) d 0 h (t+1) + layerTerm r (Fintype.card B) d 1 h t =
    (finrank K (Y E e J K 0 h (t+1)):ℤ) := by
  let U : Signed K (Rows d (r-d)) (Positions E c A J h) := action K e False
  let L := coords E c hc A J K h
  have hL : L.toLinearMap.comp (project E e J K 0 h (t+1)) = U.project.comp L.toLinearMap :=
    LinearMap.ext (coords_project E c hc e)
  rw [(positiveEquiv E e J K h (by omega : 0 < 0 + (t+1))).finrank_eq, ← L.finrank_map_eq,
    ← LinearMap.range_comp,hL, LinearMap.range_comp_of_range_eq_top _ L.range, U.project_range]
  unfold U
  rw [count,layerTerm_cells,layerTerm_cells,Nat.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [layerCell,wedgeMultiplicity,symMultiplicity,masks_card,hj,
    Fintype.card_option,h0,h1,Nat.add_zero,Nat.add_sub_cancel,Nat.succ_ne_zero,
    ite_false,one_mul,and_true,Nat.choose_succ_succ]
  split <;> push_cast;ring

theorem succ_count (B : Type) [Fintype B] (hj : Fintype.card J = Fintype.card B + 1)
    (ht : t ≤ Fintype.card B) (h : ℕ) :
    layerTerm r (Fintype.card B) d 0 h (t+1) + layerTerm r (Fintype.card B) d 1 h t =
    (finrank K (Y (Sigil.shelves B) e J K 0 h (t+1)):ℤ) := by
  obtain ⟨c,hc⟩ := colors (Sigil.shelves B) (0+(t+1)) (by omega)
  refine split_count _ e J K hj t h c hc ?_ ?_
  · rw [Fintype.card_fin,zero_add]
  · rw [Fintype.card_coe,Sigil.shelves,Stage.shelf_card _ (by omega),zero_add,
      Nat.add_sub_cancel]
end

lemma euler_sum (r b d h : ℕ) :
    euler r (b+1) d h = layerTerm r b d 0 h 0 -
      ∑ t ∈ range (b+1), (-1:ℤ)^t * (layerTerm r b d 0 h (t+1) + layerTerm r b d 1 h t) := by
  have hz : layerTerm r b d 0 h (b+1) = 0 := by
    simp [layerTerm]
  have hs := sum_range_succ' (fun t => (-1:ℤ)^t * layerTerm r b d 0 h t) (b+1)
  rw [sum_range_succ] at hs
  simp only [hz,mul_zero,add_zero,pow_zero,one_mul,pow_succ,mul_neg_one,neg_mul,
    sum_neg_distrib] at hs
  rw [← orderedEuler_sub,ordered_alternating,ordered_alternating,hs]
  simp only [mul_add,sum_add_distrib]
  ring

section
variable {V : ℕ → Type} [∀ t, AddCommGroup (V t)] [∀ t, Module K (V t)]
  [∀ t, FiniteDimensional K (V t)]

omit [CharZero K] in
theorem rank_le_euler {b : ℕ} (L : ∀ t, V (t+1) →ₗ[K] V t)
    (htop : L (b+1) = 0)
    (hker : ∀ t ≤ b, LinearMap.ker (L t) ≤ LinearMap.range (L (t+1)))
    (him : ∀ t, 0 < t → t ≤ b → LinearMap.range (L (t+1)) ≤ LinearMap.ker (L t))
    (hz : layerTerm r b d 0 h 0 = (finrank K (V 0):ℤ))
    (hdim : ∀ t ≤ b, layerTerm r b d 0 h (t+1) + layerTerm r b d 1 h t =
      (finrank K (V (t+1)):ℤ)) :
    (finrank K (V 0 ⧸ LinearMap.range (L 0)):ℤ) ≤ euler r (b+1) d h := by
  let w (t : ℕ) := finrank K (LinearMap.range (L t))
  have hw : w (b+1) = 0 := by simp [w,htop]
  have hu : (∑ t ∈ range (b+1), (-1:ℤ)^t *
      (layerTerm r b d 0 h (t+1)+layerTerm r b d 1 h t)) ≤ (w 0:ℤ) := by
    refine le_trans ?_ (le_of_eq ((boundaries_cancel w b).trans (by simp [hw])))
    refine sum_le_sum fun t ht => ?_
    have hu : t ≤ b := Nat.le_of_lt_succ (mem_range.mp ht)
    rw [hdim _ hu]
    have he := (L t).finrank_range_add_finrank_ker
    by_cases he0 : t = 0
    · rw [he0,pow_zero,one_mul,one_mul]
      subst t
      have hm := Submodule.finrank_mono (hker 0 hu)
      unfold w
      omega
    rw [le_antisymm (hker t hu) (him t (Nat.pos_of_ne_zero he0) hu)] at he
    rw [← he,Nat.cast_add]
  rw [euler_sum,hz]
  have he := (LinearMap.range (L 0)).finrank_quotient_add_finrank
  change _ + w 0 = _ at he
  omega
end

variable [LinearOrder (Option B)]
variable {D : Model.Arrows (Sigil.shelves B) K J}
    (e : A ≃ Fin d ⊕ Fin (r-d)) (H : Preserves (Sigil.shelves B) D β A 0 h)

lemma shelves_valid (B : Type) [Fintype B] : Model.Valid (Sigil.shelves B) := by
  intro t _ ht
  rw [Sigil.shelves,Stage.shelf_card _ (by omega)]

theorem general_bound (ha : Rank.Line.Nodes a) (hg : Clear a s β)
    (hj : Fintype.card J = Fintype.card B+1) (hb : 1 ≤ Fintype.card B)
    (hc : Model.Correct (Sigil.shelves B) a s ι D)
    (hz : GroundRank e J K B h) :
    (finrank K (Y (Sigil.shelves B) e J K 0 h 0 ⧸ LinearMap.range (f e H 0)):ℤ) ≤
      euler r (Fintype.card B+1) d h := by
  have he := exact_all A ha hg hj hb (shelves_valid B) hc h
  refine rank_le_euler (f e H) ?_ ?_ ?_ hz (fun t ht => succ_count e J K B hj ht h)
  · rw [← hj]; exact all_top e H
  · exact fun t ht => kernel_le e H he (by omega)
  · exact fun t ht _ => image_le e H hb (shelves_valid B) ha hc hj ht

lemma row_eq {m : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) :
    (Ranks.row m d (r-m):ℤ) = ∑ h ∈ range (r-m+1), euler r m d h := by
  rw [euler_total hm hr hd le_rfl,Ranks.row,ite_eq_left (show d < m by omega)]
  have he := Ranks.alt_eq (b:=m-1) (N:=2*m-2) (d:=d) (by omega) (by omega) (r-m)
  rw [Nat.sub_add_cancel (by omega)] at he
  rw [← he,Ranks.alt]
  exact sum_congr rfl fun i _ => by rw [show 2*m-2+(r-m)-d+i = r-d+i+m-2 by omega]

lemma euler_partial {m : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) (u : Finset ℕ) :
    ∑ h ∈ u, euler r m d h ≤ (Ranks.row m d (r-m):ℤ) := by
  rw [row_eq hm hr hd]
  let T := range (r-m+1)
  calc
    _ ≤ ∑ h ∈ u ∪ T, euler r m d h :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => euler_nonneg hm hd _ _)
    _ = _ := by
      symm
      apply sum_subset (show T ⊆ u ∪ T from subset_union_right)
      intro h _ hh
      have hn := (euler_pos_iff hm hr hd h).not.mpr (fun he =>
        hh (mem_range.mpr (Nat.lt_succ_of_le he)))
      exact le_antisymm (not_lt.mp hn) (euler_nonneg hm hd _ _)

open GammaDwork
variable {p : ℕ} [Fact p.Prime]
variable {D₁ : Model.Arrows (Sigil.shelves B) ℂ_[p] J} {b₁ : J → ℂ_[p]}
    {a₁ : B → ℂ_[p]} {s₁ : B → ℂ_[p]ˣ}

theorem sum_bound (hj : Fintype.card J = Fintype.card B+1)
    (hr : Fintype.card B+1 ≤ r) (hd : d < Fintype.card B)
    (ha : Rank.Line.Nodes a₁) (hg : Clear a₁ s₁ b₁)
    (hc : Model.Correct (Sigil.shelves B) a₁ s₁ ι D₁)
    (u : Finset ℕ) :
    (∑ h ∈ u, finrank ℂ_[p] (Y (Sigil.shelves B) e J ℂ_[p] 0 h 0 ⧸
      LinearMap.range (f e (preserves_full A b₁ h hj rfl hc) 0))) ≤
      Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1)) := by
  apply Int.ofNat_le.mp
  rw [Nat.cast_sum]
  refine le_trans ?_ (euler_partial (by omega) hr (by omega) u)
  exact sum_le_sum fun h _ => general_bound e _ ha hg hj (by omega) hc
    (Rank.Facial.word_ground p e B J hd h)
end Full
end GammaProg
end
end
