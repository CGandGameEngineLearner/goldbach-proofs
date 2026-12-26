import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPLocalCohomology
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPDimension
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Ridges
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Oriented
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPDictionary
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GaugePath

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.WholeRank
section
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

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.LevelRank
section
/- Nearby -/
section
noncomputable section
open Finset Filter Topology GammaDwork
open scoped Classical
namespace GammaProg.Full
variable {K B A J : Type} [Field K] [Fintype B] [Fintype A] [Fintype J]
variable {p : ℕ} [Fact p.Prime]

open RH RH.Toric
lemma independent (F : Subfield ℂ_[p]) (hF : Countable F) (J : Type) [Fintype J] :
    ∃ y : J → ℂ_[p], AlgebraicIndependent F y := by
  obtain ⟨e⟩ := PhasePath.cp_equiv p
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis F ℂ_[p]
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ_[p] := by
    rw [Cardinal.mk_congr e.toEquiv,Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt
    _ hT Cardinal.mk_le_aleph0 hc
  have hl : Cardinal.mk J ≤ Cardinal.mk T := by
    rw [← Cardinal.lift_injective he]
    exact Cardinal.mk_le_aleph0.trans hc.le
  obtain ⟨g⟩ := hl
  exact ⟨_,hT.1.comp g g.injective⟩

theorem nearby (a : B → ℂ_[p]) (s : B → ℂ_[p]ˣ) (v : J → ℂ_[p]) (hv : ∀ j, v j ≠ 0)
    (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ (β : J → ℂ_[p]) (w : J → ℂ_[p]), General a s β ∧
      (∀ j, ‖w j‖ < r j) ∧ ∀ j, (β j:ℂ_[p]) = (1+w j)*v j := by
  let S := Set.range a ∪ Set.range (fun i => (s i:ℂ_[p])) ∪ Set.range v
  have hf : S.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let F := Subfield.closure S
  have hF : Countable F := Cardinal.mk_le_aleph0_iff.mp <|
    (Subfield.cardinalMk_closure_le_max S).trans (max_le hf.countable.le_aleph0 le_rfl)
  have hS : S ⊆ F := Subfield.subset_closure
  obtain ⟨y,hy⟩ := independent F hF J
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0 : ‖(p:ℂ_[p])‖ < 1 := by rw [norm_p_padicComplex];exact inv_lt_one_of_one_lt₀ hp
  have ht (j) : Tendsto (fun n : ℕ => (p:ℂ_[p])^n * y j) atTop (𝓝 0) :=
    by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h0).mul_const (y j)
  choose n hn using fun j => ((ht j).norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ_[p])‖ < r j by rw [norm_zero]; exact hr j))).exists
  let w (j) := (p:ℂ_[p])^n j * y j
  have hi : AlgebraicIndependent F (fun j => (1+w j)*v j) := by
    apply Table.exchange_card hy rfl
    intro W hw j
    have hj : v j ∈ W := W.algebraMap_mem (⟨v j,hS (.inr ⟨j,rfl⟩)⟩ : F)
    have hu := W.div_mem (hw j) hj
    rw [mul_div_cancel_right₀ _ (hv j)] at hu
    have hm := W.sub_mem hu W.one_mem
    rw [add_sub_cancel_left] at hm
    have hz : (p:ℂ_[p])^n j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hb := W.div_mem hm (W.pow_mem (W.natCast_mem p) (n j))
    change ((p:ℂ_[p])^n j * y j) / (p:ℂ_[p])^n j ∈ W at hb
    rwa [mul_div_cancel_left₀ _ hz] at hb
  refine ⟨fun j => (1+w j)*v j,w,
    ⟨F,fun i => hS (.inl (.inl ⟨i,rfl⟩)),fun i => hS (.inl (.inr ⟨i,rfl⟩)),hi⟩,hn,fun _ => rfl⟩
end Full
end GammaProg
end
end

/- Gauge -/
section
noncomputable section
namespace GammaProg.Gauge
open Finset GammaDwork
variable {p : ℕ} [Fact p.Prime] {E D : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
  [NormedAddCommGroup D] [NormedSpace ℂ_[p] D] [CompleteSpace E] [CompleteSpace D]
variable (X : E →L[ℂ_[p]] E) (Y : D →L[ℂ_[p]] D)

def fall : ℕ → E →L[ℂ_[p]] E
  | 0 => 1
  | n+1 => (X - (n:ℂ_[p]) • 1) * fall n

omit [CompleteSpace E] in
lemma fall_zero (x : E) : fall X 0 x = x := rfl

omit [CompleteSpace E] in
lemma fall_succ (n : ℕ) (x : E) :
    fall X (n+1) x = X (fall X n x) - (n:ℂ_[p]) • fall X n x := rfl

omit [CompleteSpace E] in
lemma bounded (n : ℕ) : ‖fall X n‖ ≤ (‖X‖+1)^n := by
  have h : ‖(1:E →L[ℂ_[p]] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  induction n with
  | zero => rw [pow_zero];exact h
  | succ n ih =>
    rw [fall,pow_succ']
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_sub_le _ _).trans ?_) ih
      (norm_nonneg _) (by positivity))
    apply add_le_add le_rfl
    exact (norm_smul_le _ _).trans
      ((mul_le_mul (IsUltrametricDist.norm_natCast_le_one ℂ_[p] n) h (norm_nonneg _) zero_le_one).trans (by norm_num))

def coeff (w : ℂ_[p]) (n : ℕ) := w ^ n / (n.factorial : ℂ_[p])

def term (w : ℂ_[p]) (n : ℕ) := coeff w n • fall X n

def rad : ℝ := (1/4) / ((p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) * (‖X‖+1))

omit [CompleteSpace E] in
lemma rad_pos : 0 < rad X := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold rad
  positivity

variable {X Y} {w : ℂ_[p]}

omit [CompleteSpace E] in
lemma norm_term (hw : ‖w‖ < rad X) (n : ℕ) : ‖term X w n‖ ≤ (1/4:ℝ)^n := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (norm_smul_le _ _).trans ((mul_le_mul (norm_div_factorial_le w n)
    (bounded X n) (norm_nonneg _) (by positivity)).trans ?_)
  rw [← mul_pow,mul_assoc]
  exact pow_le_pow_left₀ (by positivity) ((lt_div_iff₀ (by positivity)).mp hw).le n

def move (X : E →L[ℂ_[p]] E) (w : ℂ_[p]) := ∑' n, term X w n

lemma conv (hw : ‖w‖ < rad X) : HasSum (term X w) (move X w) :=
  (Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)) (norm_term hw)).hasSum

omit [CompleteSpace E] in
lemma term_zero : term X w 0 = 1 := by simp [term,coeff,fall]

lemma bij (hw : ‖w‖ < rad X) : Function.Surjective (move X w) := by
  have ht : HasSum (fun n => term X w (n+1)) (move X w - 1) := by
    rw [hasSum_nat_add_iff]
    simpa [term_zero] using conv hw
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_right (1/4)
  have he : ‖1 - move X w‖ < 1 := by
    rw [norm_sub_rev]
    refine (ht.norm_le_of_bounded hh (fun i => by rw [← pow_succ]; exact norm_term hw _)).trans_lt ?_
    norm_num
  have hi := isUnit_one_sub_of_norm_lt_one he
  rw [sub_sub_cancel] at hi
  obtain ⟨u,hu⟩ := hi
  intro x
  refine ⟨(↑u⁻¹ : E →L[ℂ_[p]] E) x,?_⟩
  rw [← hu,← mul_apply_eq_comp,Units.mul_inv]
  rfl

lemma eval (hw : ‖w‖ < rad X) (x : E) :
    HasSum (fun n => coeff w n • fall X n x) (move X w x) :=
  (conv hw).map (ContinuousLinearMap.apply ℂ_[p] E x)
    (ContinuousLinearMap.apply ℂ_[p] E x).continuous

variable {L : D →L[ℂ_[p]] E}

omit [CompleteSpace E] [CompleteSpace D] in
lemma passive (h : ∀ x, X (L x) = L (Y x)) (x : D) (n : ℕ) :
    fall X n (L x) = L (fall Y n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fall_succ,ih,h,fall_succ,map_sub,map_smul]

lemma stable (hw : ‖w‖ < rad X) (hw' : ‖w‖ < rad Y)
    (h : ∀ x, X (L x) = L (Y x)) (x : D) : move X w (L x) = L (move Y w x) := by
  refine (eval hw _).unique ?_
  simpa only [Function.comp_def,map_smul,passive h] using (eval hw' x).map L L.continuous

omit [CompleteSpace E] [CompleteSpace D] in
lemma active (h : ∀ x, X (L x) = L (Y x) + L x) (x : D) (n : ℕ) :
    fall X (n+1) (L x) = L (fall Y (n+1) x) + ((n+1:ℕ):ℂ_[p]) • L (fall Y n x) := by
  induction n with
  | zero => simp [fall_succ,fall_zero,h]
  | succ n ih =>
    rw [fall_succ X (n+1),ih,map_add,map_smul,h,h,fall_succ Y (n+1),map_sub,map_smul]
    have hh := congrArg L (fall_succ Y n x)
    rw [map_sub,map_smul] at hh
    generalize fall Y (n+1) x = z at hh ⊢
    rw [hh]
    push_cast
    module

lemma factor (w : ℂ_[p]) (n : ℕ) :
    coeff w (n+1) * ((n+1:ℕ):ℂ_[p]) = w * coeff w n := by
  unfold coeff
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ']
  have hn : ((n+1:ℕ):ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [mul_comm ((n+1:ℕ):ℂ_[p]), ← div_div,div_mul_cancel₀ _ hn,mul_div_assoc]

lemma scale (hw : ‖w‖ < rad X) (hw' : ‖w‖ < rad Y)
    (h : ∀ x, X (L x) = L (Y x) + L x) (x : D) :
    move X w (L x) = (1+w) • L (move Y w x) := by
  let f (n : ℕ) := coeff w n • L (fall Y n x)
  have hf : HasSum f (L (move Y w x)) := by
    simpa only [Function.comp_def,map_smul,f] using (eval hw' x).map L L.continuous
  have he : HasSum (fun n => coeff w n • fall X n (L x) - f n) (w • L (move Y w x)) := by
    have ht := hf.const_smul w
    have hwf : ∀ n, coeff w (n+1) • fall X (n+1) (L x) - f (n+1) = w • f n := by
      intro n
      rw [active h,smul_add,smul_smul,factor,mul_smul]
      exact add_sub_cancel_left _ _
    have hg := (hasSum_nat_add_iff (f := fun n => coeff w n • fall X n (L x) - f n) 1).mp
      (by simpa only [hwf] using ht)
    simpa [f,fall_zero] using hg
  rw [add_smul,one_smul,add_comm]
  exact sub_eq_iff_eq_add.mp (((eval hw (L x)).sub hf).unique he)

lemma kernel {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
    (hw : ‖w‖ < rad X) (P : E →L[ℂ_[p]] V) (h : ∀ x, P x = 0 → P (X x) = 0)
    (x : E) (hx : P x = 0) : P (move X w x) = 0 := by
  have hz (n) : P (fall X n x) = 0 := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [fall_succ,map_sub,h _ ih,map_smul,ih,smul_zero,sub_zero]
  have ht := (eval hw x).map P P.continuous
  simpa only [Function.comp_def,map_smul,hz,smul_zero,tsum_zero] using ht.tsum_eq.symm
end Gauge
end GammaProg
end
end

/- Stable -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg GammaProg.Gauge
open scoped Classical
namespace GpFruit.Stage
open Silent.Tate Word.Slots
variable {p d k : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)

omit [DecidableEq B] in
lemma var_trim (i : Option B) (x : Sheet p A B 0) (hx : trim p A B 0 x = 0) :
    trim p A B 0 (mulVar i x) = 0 := by
  change Fiber.Shell.P p A (none : Option B) x = 0 at hx
  change Fiber.Shell.P p A (none : Option B) (mulVar i x) = 0
  change Fiber.Shell.Space p A (Option B) at x
  erw [Fiber.Shell.P_iff _ i] at hx ⊢
  rw [← mul_apply_eq_comp,← pow_succ,pow_succ',mul_apply_eq_comp]
  exact Fiber.Shell.var_rel i _ hx

omit [DecidableEq B] in
lemma trim_pass (i : Option B) (x : Sheet p A B 0) :
    trim p A B 0 (mulVar i (trim p A B 0 x)) = trim p A B 0 (mulVar i x) := by
  have h := var_trim i (trim p A B 0 x - x) (by rw [map_sub,trim_sq,sub_self])
  rwa [map_sub,map_sub,sub_eq_zero] at h

omit [Fintype A] [DecidableEq B] in
lemma reorder_move (σ : Perm A) (i : Option B) (x : Sheet p A B 0) :
    reorder σ (mulVar i x) = mulVar i (reorder σ x) := by
  suffices h : ((reorder σ).comp (mulVar i) : Maps p A B 0 0) =
      (mulVar i).comp (reorder σ) from DFunLike.congr_fun h x
  apply ext_basis
  intro a m
  simp only [ContinuousLinearMap.comp_apply,mulVar,reorder_basis,shift_basis]

omit [DecidableEq B] in
lemma project_pass (i : Option B) (x : Sheet p A B 0) :
    project e p B 0 (mulVar i x) = trim p A B 0 (mulVar i (project e p B 0 x)) := by
  simp only [project,Nuclear.average_apply,acting_apply,permute,ContinuousLinearMap.comp_apply,
    map_smul,map_sum,reorder_move,trim_pass]

omit [DecidableEq B] in
lemma var_project (i : Option B) (x : Sheet p A B 0) (hx : project e p B 0 x = 0) :
    project e p B 0 (mulVar i x) = 0 := by rw [project_pass,hx,map_zero,map_zero]

abbrev startM (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)
    (j : Option (Option B)) : Maps p A B 1 0 := plain A hb S (Nat.succ_le_succ (Nat.zero_le _)) j

lemma var_plain (j : Option (Option B)) (i : Option B) (x : Sheet p A B 1) :
    mulVar i (startM A hb S j x) = startM A hb S j (mulVar i x) +
      (if some i = j then startM A hb S j x else 0) := by
  have H := Drift.allRows_var A (Drift.translate p j) (step hb S (t:=0) (Nat.succ_le_succ (Nat.zero_le _)) j) i x
  change startM A hb S j (mulVar i x) = (1:ℂ_[p]) • mulVar i (startM A hb S j x) +
    Raw.shiftBy p j i • startM A hb S j x at H
  rw [H,one_smul,Raw.shiftBy]
  split <;> simp

def Witness (v : Option B → ℂ_[p]) (F : Sheet p A B 0 →L[ℂ_[p]] V) :=
  (∀ x, project e p B 0 x = 0 → F x = 0) ∧
    ∀ (i : Option B) (x : Sheet p A B 1),
      F (startM A hb S (some i) x) = v i • F (startM A hb S none x)

def speed (p : ℕ) [Fact p.Prime] (A : Type) (i : Option B) : ℝ :=
  min (rad (mulVar i : Maps p A B 0 0)) (rad (mulVar i : Maps p A B 1 1))

omit [Fintype A] [DecidableEq B] in
lemma speed_pos (i : Option B) : 0 < speed p A i := lt_min (rad_pos _) (rad_pos _)

variable {e S hb} {v : Option B → ℂ_[p]} {F : Sheet p A B 0 →L[ℂ_[p]] V}

lemma Witness.shift (h : Witness e hb S v F) {i : Option B} {w : ℂ_[p]} (hwi : ‖w‖ < speed p A i) :
    ∃ G, Witness e hb S (fun j => if i = j then (1+w)*v j else v j) G ∧
      Set.range G = Set.range F := by
  let X := (mulVar i : Maps p A B 0 0)
  let Y := (mulVar i : Maps p A B 1 1)
  have hx : ‖w‖ < rad X := lt_of_lt_of_le hwi (min_le_left _ _)
  have hy : ‖w‖ < rad Y := lt_of_lt_of_le hwi (min_le_right _ _)
  refine ⟨F.comp (move X w),⟨fun x hp => h.1 _ (kernel hx _ (var_project e i) x hp),?_⟩,?_⟩
  · intro j x
    have hn : ∀ z, X (startM A hb S none z) = startM A hb S none (Y z) := by
      intro z
      simpa only [reduceCtorEq,ite_false,add_zero] using var_plain hb S none i z
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,stable hx hy hn]
    by_cases hj : i = j
    · subst j
      have hj' : ∀ z, X (startM A hb S (some i) z) =
          startM A hb S (some i) (Y z) + startM A hb S (some i) z := by
        intro z
        simpa only [ite_true] using var_plain hb S (some i) i z
      simp only [ite_true]
      rw [Gauge.scale hx hy hj',map_smul,h.2,mul_smul]
    · have hj' : ∀ z, X (startM A hb S (some j) z) = startM A hb S (some j) (Y z) := by
        intro z
        simpa only [Option.some.injEq,ite_eq_right hj,add_zero] using var_plain hb S (some j) i z
      simp only [ite_eq_right hj]
      rw [stable hx hy hj',h.2]
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨move X w x,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := bij hx x
      exact ⟨z,rfl⟩

lemma Witness.vary (h : Witness e hb S v F) (w : Option B → ℂ_[p])
    (hw : ∀ i, ‖w i‖ < speed p A i) (I : Finset (Option B)) :
    ∃ G, Witness e hb S (fun j => if j ∈ I then (1+w j)*v j else v j) G ∧
      Set.range G = Set.range F := by
  induction I using Finset.induction_on with
  | empty => exact ⟨F,by simpa only [notMem_empty,ite_false] using h,rfl⟩
  | @insert i I hi ih =>
    obtain ⟨G,hG,hE⟩ := ih
    obtain ⟨D,hD,hR⟩ := hG.shift (hw i)
    refine ⟨D,?_,hR.trans hE⟩
    convert hD using 1
    funext j
    by_cases he : i = j
    · subst j
      simp [hi]
    · simp [he,Ne.symm he]

lemma Witness.generic (h : Witness e hb S v F) (hv : ∀ j, v j ≠ 0)
    (a : B → ℂ_[p]) (s : B → ℂ_[p]ˣ) :
    ∃ (β : Option B → ℂ_[p]) (G : Sheet p A B 0 →L[ℂ_[p]] V), Full.General a s β ∧
      Witness e hb S (fun i => (β i:ℂ_[p])) G ∧ Set.range G = Set.range F := by
  obtain ⟨β,w,hβ,hw,he⟩ := Full.nearby a s v hv (speed p A) (speed_pos (p:=p) (A:=A))
  obtain ⟨G,hG,hE⟩ := h.vary w hw univ
  exact ⟨β,G,hβ,by simpa only [he,mem_univ,ite_true] using hG,hE⟩
end Stage
end GpFruit
end
end

/- Heights -/
section
-- Weight comparisons adapted from DswStepPerturbedSawinSum/Dictionary by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Finset Equiv GammaDwork GammaProg Module
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate Thin.Ordered Word
variable {p d k h r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
    {β : Option B → ℂ_[p]} {F : Ball p (Letters B A 0) →L[ℂ_[p]] V}

lemma Witness.pass {v : Option B → ℂ_[p]} (H : Witness e hb S v F)
    (x : Sheet p A B 0) : F (project e p B 0 x) = F x := by
  have hz := H.1 _ (show project e p B 0 (project e p B 0 x - x) = 0
    by rw [map_sub,project_idem,sub_self])
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hz)

omit [DecidableEq B] in
lemma small_part {F : Ball p (Letters B A 0) →L[ℂ_[p]] V} {W : Submodule ℂ_[p] V}
    (hw : ∀ x : Letters B A 0, measure B A 0 x < h → F (basis p x) ∈ W)
    (x : Ball p (Letters B A 0)) (hx : ∀ y : Letters B A 0, h ≤ measure B A 0 y → x y = 0) :
    F x ∈ W := by
  let a := (heights B A).finite 0 h
  have he : truncProj a.toFinset x = x := by
    apply WeightedC0.ext
    intro z
    rw [truncProj_apply]
    split
    · rfl
    · rename_i hz
      exact (hx z (le_of_not_ge fun h' => hz (a.mem_toFinset.mpr h'))).symm
  rw [← he,trunc_columns,map_sum]
  apply W.sum_mem
  intro y _
  rw [map_smul]
  by_cases hl : h ≤ measure B A 0 y
  · rw [hx y hl,zero_smul]
    exact W.zero_mem
  exact W.smul_mem _ (hw _ (lt_of_not_ge hl))

abbrev born (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)
    (j : Option (Option B)) : Ball p (Letters B A 1) →L[ℂ_[p]] Ball p (Letters B A 0) :=
  startM A hb S j

variable (A hb S) in
lemma part_low (j : Option (Option B)) (x : Letters B A 1)
    (y : Letters B A 0) (hy : measure B A 1 x ≤ measure B A 0 y) :
    (pack p _ (Model.lift (Sigil.shelves B) A 0
      (inked hb S (padicValSubring p).subtype 0 j) (unitVec ℂ_[p] x))
     - born A hb S j (basis p x)) y = 0 := by
  have ht : 0+1 ≤ Fintype.card B+1 := by omega
  erw [← plainEntry_top A hb S _ ht,WeightedC0.sub_apply,pack_apply,
    Sigil.portion_apply,sub_eq_zero]
  rcases hy.eq_or_lt with he | he
  · rw [ite_eq_left he.symm]
    exact Bounded.entry ((heights B A).finite _) (plain_bounded A hb S ht j) x y
  rw [ite_eq_right he.ne']
  exact ((plain_bounded A hb S ht j).lower x y he).symm

lemma Witness.letter {W : Submodule ℂ_[p] V}
    (H : Witness e hb S (fun i => (β i:ℂ_[p])) F)
    (hw : ∀ x : Letters B A 0, measure B A 0 x < h → F (basis p x) ∈ W)
    (i : Option B) (x : Letters B A 1) (hx : measure B A 1 x = h) :
    F (pack p _ (Model.edge (Sigil.shelves B)
      (stencil hb S (padicValSubring p).subtype) β A 0 i (unitVec ℂ_[p] x))) ∈ W := by
  have hp (j : Option (Option B)) := small_part hw _ (fun y hy =>
    part_low A hb S j x y (hx.trans_le hy))
  simp only [map_sub] at hp
  have he := W.sub_mem (hp (some i)) (W.smul_mem (β i : ℂ_[p]) (hp none))
  erw [H.2,smul_sub,sub_sub_sub_cancel_right] at he
  erw [Model.edge,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,map_sub,map_smul]
  exact he

lemma Witness.edge {W : Submodule ℂ_[p] V}
    (H : Witness e hb S (fun i => (β i:ℂ_[p])) F)
    (hw : ∀ x : Letters B A 0, measure B A 0 x < h → F (basis p x) ∈ W)
    (i : Option B) (x : Model.Dict (Sigil.shelves B) A ℂ_[p] 1)
    (hx : Model.Pure (Model.weight (Sigil.shelves B) 1) h x) :
    F (pack p _ (Model.edge (Sigil.shelves B)
      (stencil hb S (padicValSubring p).subtype) β A 0 i x)) ∈ W := by
  have he : x = ∑ z ∈ x.support, x z • unitVec ℂ_[p] z := by
    simp only [unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single x).symm
  rw [he,map_sum,map_sum,map_sum]
  refine W.sum_mem fun z hz => ?_
  rw [map_smul,map_smul,map_smul]
  exact W.smul_mem _ (H.letter hw i z (hx z (Finsupp.mem_support_iff.mp hz)))

variable [LinearOrder (Option B)]

lemma Witness.boundary {W : Submodule ℂ_[p] V}
    (H : Witness e hb S (fun i => (β i:ℂ_[p])) F)
    (hw : ∀ x : Letters B A 0, measure B A 0 x < h → F (basis p x) ∈ W)
    (y : Model.Chain (Sigil.shelves B) A (Option B) ℂ_[p] 0 1)
    (hy : Model.Level (Sigil.shelves B) 0 h 1 y) :
    F (pack p _ (Model.boundary (Sigil.shelves B)
      (stencil hb S (padicValSubring p).subtype) β 0 0 y ∅)) ∈ W := by
  rw [boundary_with _ _ _ _ _ _ (inferInstance : DecidableEq (Option B)),
    map_sum,map_sum]
  refine W.sum_mem fun i _ => ?_
  rw [map_smul,map_smul]
  exact W.smul_mem _ (H.edge hw i _ (hy.2 _))

variable (e hb S) in
lemma groundPro (h : ℕ) : Projection (still e hb S) false h :=
  Projection.of_basis (fun _ _ => proj_support e p) (fun x => proj_vanish e x) _ _

variable (e hb S) in
lemma groundChar : Character (still e hb S) e false :=
  character_of_rows e fun g x => proj_point (p:=p) (t:=0) (B:=B) e g x


omit [DecidableEq B] in
lemma lifts {C : Data p (Option B) (Letters B A)} {side : Bool}
    (hp : Projection C side h) {D : Model.Arrows (Sigil.shelves B) ℂ_[p] (Option B)}
    {T : Ball p (Letters B A (bottom side)) → Prop}
    (hs : Column.Preserves (Sigil.shelves B) D β A (bottom side) h)
    (HL : ∀ y : Model.Chain (Sigil.shelves B) A (Option B) ℂ_[p] (bottom side) 1,
      Model.Level (Sigil.shelves B) (bottom side) h 1 y →
      T (C.proj (bottom side) (pack p _
        (Model.boundary (Sigil.shelves B) D β (bottom side) 0 y ∅))))
    (z : Column.Y (Sigil.shelves B) e (Option B) ℂ_[p] (bottom side) h 1) :
    T (hp.factor e (Option B) (Column.f e hs 0 z)) := by
  obtain ⟨x,rfl⟩ := Column.representatives (Sigil.shelves B) e z
  rw [Column.f_classMap,Projection.factor_map,← Column.lower_project,Column.lower_apply]
  exact HL _ (Column.level (Sigil.shelves B)
    (Column.project (Sigil.shelves B) e (Option B) ℂ_[p] (bottom side) h 1 x))

set_option maxHeartbeats 360000 in
lemma Witness.relation {W : Submodule ℂ_[p] V}
    (H : Witness e hb S (fun i => (β i:ℂ_[p])) F)
    (hw : ∀ x : Letters B A 0, measure B A 0 x < h → F (basis p x) ∈ W)
    (hs : Column.Preserves (Sigil.shelves B)
      (stencil hb S (padicValSubring p).subtype) β A 0 h)
    (z : Column.Y (Sigil.shelves B) e (Option B) ℂ_[p] 0 h 1) :
    F ((groundPro e hb S h).factor e (Option B) (Column.f e hs 0 z)) ∈ W := by
  refine lifts (T:=fun z => F z ∈ W) (groundPro e hb S h) hs ?_ z
  intro y hy
  exact (H.pass _).symm ▸ H.boundary hw y hy
end Stage
end GpFruit
end
end

/- LevelRank -/
section
-- Weight comparisons adapted from DswStepPerturbedSawinSum/Dictionary by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Finset Equiv GammaDwork GammaProg Module
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate Thin.Ordered Word
variable {p d k h r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
    {β : Option B → ℂ_[p]} {F : Ball p (Letters B A 0) →L[ℂ_[p]] V}

variable [LinearOrder (Option B)]

def spanAt (F : Ball p (Letters B A 0) →L[ℂ_[p]] V) (h : ℕ) : Submodule ℂ_[p] V :=
  Submodule.span ℂ_[p] {v | ∃ x, measure B A 0 x < h ∧ v = F (basis p x)}

omit [LinearOrder (Option B)] [DecidableEq B] in
lemma atSpan (x : Letters B A 0) (hx : measure B A 0 x < h) :
    F (basis p x) ∈ spanAt F h :=
  Submodule.subset_span ⟨x,hx,rfl⟩

variable (A hb S) in
abbrev topSymbol (β : Option B → ℂ_[p]) (h : ℕ) :=
  Column.preserves_full A β h Fintype.card_option rfl
    (stencil_correct hb S (padicValSubring p).subtype)

variable (e hb S) in
abbrev expense (β : Option B → ℂ_[p]) (h : ℕ) :=
  finrank ℂ_[p] (Column.Y (Sigil.shelves B) e (Option B) ℂ_[p] 0 h 0 ⧸
    LinearMap.range (Column.f e (topSymbol A hb S β h) 0))

theorem Witness.levels (H : Witness e hb S (fun i => (β i:ℂ_[p])) F) (h : ℕ) :
    Nuclear.Within (spanAt F h) (∑ j ∈ range h, expense e hb S β j) := by
  induction h with
  | zero =>
    rw [range_zero,sum_empty]
    apply Nuclear.Within.zero.sub
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (Nat.not_lt_zero _ hx).elim
  | succ h ih =>
    rw [sum_range_succ]
    refine ih.layer (Column.f e (topSymbol A hb S β h) 0)
      (F.toLinearMap.comp ((groundPro e hb S h).factor e (Option B)))
      (H.relation (fun x hx => atSpan x hx) _) ?_ le_rfl
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rcases (Nat.le_of_lt_succ hx).eq_or_lt with he | he
    · obtain ⟨y,hy⟩ := (groundPro e hb S h).hits e (Option B) (groundChar e hb S) x he
      apply Submodule.mem_sup_right
      refine ⟨y,?_⟩
      erw [LinearMap.comp_apply,hy]
      exact H.pass _
    exact Submodule.mem_sup_left (atSpan x he)

omit [LinearOrder (Option B)] [DecidableEq B] in
lemma bounded_spans {N : ℕ} (hbnd : ∀ h, Nuclear.Within (spanAt F h) N) :
    Nuclear.Within F.toLinearMap.range N := by
  let size (h : ℕ) := finrank ℂ_[p] (spanAt F h)
  have hf : (Set.range size).Finite :=
    (Set.finite_Iic N).subset (by rintro _ ⟨h,rfl⟩; exact (hbnd h).2)
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := hf.isCompact.exists_isGreatest (Set.range_nonempty _)
  have hz (x : Letters B A 0) : F (basis p x) ∈ spanAt F n := by
    let m := n + measure B A 0 x + 1
    have hm := (hbnd m).1
    have he : spanAt F n = spanAt F m := by
      apply Submodule.eq_of_le_of_finrank_le _ (hn ⟨m,rfl⟩)
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact atSpan y (by dsimp [m];omega)
    rw [he]
    exact atSpan x (by dsimp [m];omega)
  refine (hbnd n).sub ?_
  rintro _ ⟨x,rfl⟩
  have hn' := (hbnd n).1
  have hc := (spanAt F n).isClosed_of_finiteDimensional
  apply hc.mem_of_tendsto ((RH.Toric.hasSum_points x).map F F.continuous)
  exact Filter.Eventually.of_forall fun s => (spanAt F n).sum_mem fun j _ => by
    rw [Function.comp_apply,map_smul]
    exact (spanAt F n).smul_mem _ (hz j)

variable [LinearOrder A] {e' : A ≃ Fin d ⊕ Fin (r-d)}

theorem Witness.h0 {v : Option B → ℂ_[p]}
    (H : Witness e' hb S v F) (hv : ∀ i, v i ≠ 0)
    (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B) :
    Nuclear.Within F.toLinearMap.range
      (Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  let φ := (padicValSubring p).subtype
  obtain ⟨β,G,hβ,hG,he⟩ := H.generic hv (Sigil.alpha φ S) (Sigil.scales φ S)
  have he' : F.toLinearMap.range = G.toLinearMap.range := SetLike.ext' he.symm
  rw [he']
  apply bounded_spans
  intro h
  obtain ⟨hf,hm⟩ := hG.levels h
  exact ⟨hf,hm.trans (Full.sum_bound e' Fintype.card_option hr hd
    (Fiber.Symbol.alpha_nodes φ S) (Or.inl hβ) (stencil_correct hb S φ) (range h))⟩
end Stage
end GpFruit
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Folded
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}

open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
variable [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

def scale (c : ℂ_[p]) (U : Block p) : Block p :=
  ⟨_,_,c • U.op,U.nuc.smul c⟩

lemma scale_trace (c : ℂ_[p]) (U : Block p) (j : ℕ) :
    (scale c U).trace j = c^j * U.trace j := by
  change nuclearTrace ((c • U.op)^j) = _
  rw [smul_pow,nuclearTrace_smul]
  rfl

lemma scale_dim (c : ℂ_[p]) (U : Block p) (z : ℂ_[p]) :
    (scale c U).dim z = U.dim (z*c) := GpFruit.Spectrum.mult_smul U.op c z

variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]

def period (n d : ℕ) [LinearOrder (Positions n d)] (hp : 2 ≤ p)
    (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y) : PeriodComplex p :=
  (Stage.cube (Equiv.refl (Positions n d)) hp ht (place_cycle h.based)).total.folded

theorem PeriodTrace (h : Regular b τ x y) (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t))
    (hd : d < n) (hr : Stage.Restored p (Fin t) (Equiv.refl (Positions n d))) :
    Signed (signal b n d τ x y)
      (scale (sign p τ n) (period n d hp ht h).even)
      (scale (sign p τ n) (period n d hp ht h).odd) := by
  intro j hj
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  let C := Stage.cube (Equiv.refl (Positions n d)) hp ht (place_cycle h.based)
  rw [scale_trace,scale_trace,← mul_sub,h.projection hp hd j]
  exact congrArg (sign p τ n ^ j * ·) (((C.total.trace_eq hj).trans
    (C.trace_eq hj)).trans (projected_cycle hp ht hd h.based hr j)).symm

/- The saturated boundary comparison is the restoration argument of
   DswStepPerturbedSawinSum.Complete by @xiao-qiu-qiu, 10423e4295. -/
theorem restored (p : ℕ) [Fact p.Prime] (hd : d < t) :
    Stage.Restored p (Fin t) (Equiv.refl (Positions n d)) := by
  intro π q a hq ha U V hu hv h
  exact Rank.Facial.super_projected (Equiv.refl (Positions n d))
    (by simpa only [Fintype.card_fin]) hq ha hu hv h

theorem signed (h : Regular b τ x y) (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t))
    (hd : d < t) (hn : d < n) :
    Signed (signal b n d τ x y)
      (scale (sign p τ n) (period n d hp ht h).even)
      (scale (sign p τ n) (period n d hp ht h).odd) :=
  PeriodTrace h hp ht hn (restored p hd)

omit [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))] in
theorem finite_signal (h : Regular b τ x y) (hp : 2 ≤ p) (hd : d < t) (s : ℕ) :
    ∃ (r : Finset ℂ_[p]) (a c : ℂ_[p] → ℕ), PowerData (signal b (t+1+s) d τ x y) r a c := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  have ht : 1 ≤ Fintype.card (Fin t) := by rw [Fintype.card_fin];omega
  have hq : 1 ≤ Real.sqrt (p^b:ℕ) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  exact (signed h hp ht hd (show d < t+1+s by omega)).finite
    (h.integral (by omega)) hq (h.growth (by omega) (by omega) s)

end Labels
end GammaProg
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GaugeRows
section
/- Transport of the linear presentation to the corrected rows. -/
open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Cut (Live)
open Rank.Line Rank.Tate
open Float (rawSpace quotient proj incl)
open Raw.Canonical.Gauge (pair Legal pair_x pair_y pair_hit pair_up pair_zero err)
variable {p t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D : Stage p B} {a : Option B → ℕ}

lemma Move.square_coeff (h : Move S D 2 1) :
    Raw.powerUp (Raw.powerUp S.coeff) = D.coeff := by
  funext i j
  have hh := h.1 i j
  have he : Option.map (1:Perm (Option B)) j = j := by cases j <;> rfl
  rw [he,Raw.evolve,sq,pow_mul] at hh
  exact hh.symm

lemma Move.square_scalar (h : Move S D 2 1) (i : Option B) :
    D.scalar i = S.scalar i ^ (p*p) := by
  rw [← sq];exact h.scalar i

def decode (D : Stage p B) (t : ℕ) : rawSpace p B →L[ℂ_[p]] quotient p B :=
  (D.change t).u.comp (D.vertical.project D.chart t)

def encode (D : Stage p B) (t : ℕ) : quotient p B →L[ℂ_[p]] rawSpace p B :=
  (D.vertical.lift D.chart t).comp (D.change t).f

lemma decode_live (D : Stage p B) (t : ℕ) (x : rawSpace p B) :
    Live (usable t) (D.decode t x) :=
  (D.change t).live_u (D.vertical.projected D.chart t x)

lemma encode_live (D : Stage p B) (t : ℕ) (x : quotient p B) :
    Live (Raw.valid t ∅) (D.encode t x) :=
  D.vertical.lifted D.chart t _

lemma decode_norm (D : Stage p B) (t : ℕ) : ‖D.decode t‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (D.change t).tu.norm (norm_nonneg _) (D.vertical.norm_project D.chart t))

lemma encode_norm (D : Stage p B) (t : ℕ) : ‖D.encode t‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (D.vertical.norm_lift D.chart t) (norm_nonneg _) (D.change t).tf.norm)

lemma decode_encode (D : Stage p B) {x : quotient p B} (hx : Live (usable t) x) :
    D.decode t (D.encode t x) = x := by
  rw [decode,encode,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    D.vertical.project_lift D.chart ((D.change t).live hx),Change.uf_apply]

lemma decode_line (D : Stage p B) (j : Option (Option B)) {x : rawSpace p B}
    (hx : Live (Raw.valid (t+1) ∅) x) :
    D.adjustedLine t j (D.decode (t+1) x) = D.decode t (Raw.along p (Raw.raiseX j) x) := by
  rw [adjusted_apply,decode,ContinuousLinearMap.comp_apply,Change.fu_apply,
    D.vertical.line_apply D.chart hx]
  rfl

lemma decode_col (D : Stage p B) (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1)
    (j : Option B) {x : rawSpace p B} (hx : Live (Raw.valid t ∅) x) :
    D.decode t (Raw.Canonical.Dx D.coeff j x) = D.baseCol j (D.decode t x) := by
  rw [decode,ContinuousLinearMap.comp_apply,← D.vertical.column_apply D.chart hx,
    (D.change t).reverse hb ht j (D.vertical.projected D.chart t _)]
  rfl

def route (S D : Stage p B) (t : ℕ) (a : Option B → ℕ) :=
  (D.decode t).comp ((pair S.coeff t ∅ a).comp (incl S.chart t))

lemma route_live (S D : Stage p B) (t : ℕ) (a : Option B → ℕ) (x : quotient p B) :
    Live (usable t) (route S D t a x) := D.decode_live t _

lemma route_norm (S D : Stage p B) (t : ℕ) (a : Option B → ℕ) : ‖route S D t a‖ ≤ 1 := by
  have hi : ‖incl S.chart t‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (norm_extend _) (norm_nonneg _) (norm_extend _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (D.decode_norm t) (norm_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (Raw.Canonical.Gauge.bridge_bound _ _ _ _ _) (norm_nonneg _) hi)))

lemma pair_live (S : Stage p B) (t : ℕ) (M : Finset B) (a : Option B → ℕ) (x : rawSpace p B) :
    Live (Raw.valid t M) (pair S.coeff t M a x) := Raw.Canonical.Gauge.bridge_live _ _ _ _ _ _

lemma route_kill (h : Move S D 2 1) (ha : Legal p t a)
    (i : B) (x : rawSpace p B) (hx : Live (Raw.valid t (insert i ∅)) x) :
    D.decode t (pair S.coeff t ∅ a (Raw.Dy S.coeff i x)) = 0 := by
  have he := pair_y S.coeff ha (mem_insert_self i ∅) hx
  rw [h.square_coeff] at he
  have he' : pair S.coeff t ∅ a (Raw.Dy S.coeff i x) =
      Raw.Canonical.Dy D.coeff i (pair S.coeff t (insert i ∅) a x) := by
    convert he using 3
    ext k
    by_cases hk : k = i <;> simp [hk]
  rw [he',decode,ContinuousLinearMap.comp_apply,
    D.vertical.kill D.chart (S.pair_live _ _ _ _),map_zero]

lemma route_apply (h : Move S D 2 1) (ha : Legal p t a)
    {x : rawSpace p B} (hx : Live (Raw.valid t ∅) x) :
    route S D t a (proj S.chart t x) = D.decode t (pair S.coeff t ∅ a x) := by
  conv_rhs => rw [Float.resolution S.chart t x hx,map_add,map_add,map_sum,map_sum]
  have he (i : B) := route_kill h ha i _ (Float.hom_live (t:=t) S.chart (notMem_empty i) x)
  simp only [he,sum_const_zero,add_zero]
  rfl

lemma route_col (h : Move S D 2 1) (ha : Legal p t a)
    (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1) (j : Option B)
    (x : quotient p B) (hx : Live (usable t) x) :
    route S D t a (S.baseCol j x) =
      ((↑(p*p:ℕ)):ℂ_[p]) • D.baseCol j (route S D t a x) +
      (a j:ℂ_[p]) • route S D t a x := by
  have hi := Float.included S.chart t x
  have he := Float.project_dx S.chart hi j
  rw [Float.project_included S.chart x hx] at he
  rw [baseCol,← he,route_apply h ha (Float.dx_live S.coeff j _ hi),pair_x S.coeff ha j hi,
    h.square_coeff,map_add,map_smul,map_smul,D.decode_col hb ht j
      (S.pair_live _ _ _ _)]
  rfl


lemma route_up (h : Move S D 2 1) (ha : Legal p 0 a) (j : Option B)
    (hj : a j + 1 < p*p) (x : quotient p B) (hx : Live (usable 1) x) :
    route S D 0 (Raw.up a j) (S.line (some j) x) = route S D 0 a (S.line none x) := by
  have hu : Legal p 0 (Raw.up a j) := by
    apply Raw.Canonical.Gauge.legal_zero
    intro k
    by_cases he : k = j
    · simpa [Raw.up,he] using hj
    simpa [Raw.up,he] using ha.1 k
  have hi := Float.included S.chart 1 x
  rw [line_base S 0 _ _ hx,line_base S 0 none _ hx,route_apply h hu (Float.times_live _ _ hi),
    route_apply h ha (Float.times_live _ _ hi),Raw.raise_zero,pair_up _ _ _ hi]

lemma route_hit (h : Move S D 2 1) (ha : ∀ j, a j < p*p) (j : Option B)
    (hj : a j = p*p-1) (x : quotient p B) (hx : Live (usable 1) x) :
    route S D 0 (Raw.reset a j) (S.line (some j) x) =
    D.adjustedLine 0 (some j) (route S D 1 a x) := by
  have hu : Legal p 0 (Raw.reset a j) := by
    apply Raw.Canonical.Gauge.legal_zero
    intro k
    rw [Raw.reset]
    split
    · exact Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : p.Prime).pos
    exact ha k
  have hi := Float.included S.chart 1 x
  rw [line_base S 0 _ _ hx,route_apply h hu (Float.times_live _ _ hi),pair_hit _ hj hi]
  exact (D.decode_line _ (S.pair_live _ _ _ _)).symm

lemma route_zero (h : Move S D 2 1) (ha : ∀ j, a j < p*p) (j : Option B)
    (hj : a j = p*p-1) (x : quotient p B) (hx : Live (usable 1) x) :
    route S D 0 a (S.line none x) = D.adjustedLine 0 none (route S D 1 a x) := by
  have hi := Float.included S.chart 1 x
  rw [line_base S 0 _ _ hx,route_apply h (Raw.Canonical.Gauge.legal_zero ha)
    (Float.times_live _ _ hi),Raw.raise_zero,pair_zero _ hj hi]
  have he := D.decode_line none (S.pair_live 1 ∅ a (incl S.chart 1 x))
  rw [Raw.raise_zero] at he
  exact he.symm


open Rank.Lift Digits Silent.Tate
variable (hb : 1 ≤ Fintype.card B) (h : Move S D 2 1)
variable {I : Finset (Option B)}

abbrev RouteBoard (hb : 1 ≤ Fintype.card B) (S D : Stage p B) (t : ℕ)
    (ht : t ≤ Fintype.card B+1) (a : Option B → ℕ) :=
  Lifting (panel hb S t ht) (panel hb D t ht) 1 ((p*p:ℕ):ℂ_[p]) (fun j => (a j:ℂ_[p]))
    1 (route S D t a)

include h in
lemma route_exists (ht : t ≤ Fintype.card B+1) (ha : Legal p t a) :
    Nonempty (RouteBoard hb S D t ht a) := by
  refine lift_live _ _ zero_le_one le_rfl 1 (IsUltrametricDist.norm_natCast_le_one _ _)
    (fun _ => IsUltrametricDist.norm_natCast_le_one _ _) _ ?_ ?_ ?_
  · intro i j
    rw [one_pow]
    exact (Rank.Tate.term_norm _ _).trans (((route S D t a).le_opNorm _).trans
      (mul_le_one₀ (route_norm _ _ _ _) (norm_nonneg _) (Rank.Tate.basis_norm _).le))
  · intro x _
    exact (panel_live (S:=D) hb ht _).mpr (route_live _ _ _ _ _)
  intro j x hx
  rw [panel_col,panel_col]
  exact route_col h ha hb ht j x ((panel_live (S:=S) hb ht _).mp hx)

lemma dart_legal (a : Darts (p*p) I) :
    Legal p I.card (Grid.digits a.val) := by
  refine ⟨fun i => (a.val i).isLt,Word.Layer.bound (I:=I) ?_,Word.Layer.bound (I:=I) ?_⟩
  · exact fun j hj => (Raw.Canonical.Gauge.split_max (a.property j hj)).1
  exact fun j hj => (Raw.Canonical.Gauge.split_max (a.property j hj)).2

def pairBoard (hi : I.card = t) (a : Darts (p*p) I) :
    RouteBoard hb S D t (available hi) (Grid.digits a.val) :=
  Classical.choice (route_exists hb h (available hi) (hi ▸ dart_legal a))

lemma pairRead (hi : I.card = t) (a : Darts (p*p) I) (x : Free p B t) :
    read hb D t (available hi) ((pairBoard hb h hi a).base x) =
    route S D t (Grid.digits a.val) (read hb S t (available hi) x) :=
  (pairBoard hb h hi a).square x

lemma pairVar (hi : I.card = t) (a : Darts (p*p) I) :
    (Drift.cartier p 1 (p*p) (Grid.digits a.val)).affine (pairBoard hb h hi a).base :=
  (pairBoard hb h hi a).base_var

variable (A : Type) [Fintype A]
def spreadPair (hi : I.card = t) (a : Darts (p*p) I) : Maps p A B t t :=
  fanout A (Drift.cartier p 1 (p*p) (Grid.digits a.val)) (pairBoard hb h hi a).base

lemma spreadDown (hi : I.card = t) (a : Darts (p*p) I) :
    Down A (spreadPair hb h A hi a) := by
  cases t with
  | zero =>
    let f := Drift.cartier p 1 (p*p) (Grid.digits a.val)
    have hf : f.scale ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (Fact.out : p.Prime).ne_zero)
    let V := pairBoard hb h hi a
    exact descend_cross A hf V.base_var V.upper_var V.chain
  | succ t => exact Down.positive _

variable [LinearOrder (Option B)]

def convertRows : Maps p A B 0 0 :=
  blend S.scalar 1 ∅ (spreadPair hb h A (I:=∅) rfl)

lemma convert_comm (σ : Perm A) (x : Sheet p A B 0) :
    permute A p B 0 σ (convertRows hb h A x) = convertRows hb h A (permute A p B 0 σ x) := by
  simp only [convertRows,blend,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    map_sum,map_smul]
  refine sum_congr rfl fun a _ => congrArg (_ • ·) ?_
  exact DFunLike.congr_fun (commute_permute σ (pairVar hb h rfl a) (spreadDown hb h A _ _)) x

end GpFruit.Stage

/- The bottom degree of the chain comparison. -/
namespace GpFruit.Drift
open Silent.Tate
variable {J : Type}
theorem idle_pair (p : ℕ) [Fact p.Prime] (π : Perm J) (i : J) (a : J → ℕ) :
    (cartier p π (p*p) (Raw.up a i)).comp (translate p (some i)) =
      (cartier p π (p*p) a).comp (translate p none) := by
  refine ext rfl rfl fun k => ?_
  simp only [comp,cartier,translate,offset,Perm.one_apply,one_mul,Raw.up,Raw.shiftBy,
    Option.some.injEq,reduceCtorEq,ite_false,Nat.cast_zero,neg_zero,Nat.cast_add]
  by_cases hk : k=i <;> simp [hk]

theorem zero_pair (p : ℕ) [Fact p.Prime] (π : Perm J) (a : J → ℕ) :
    (cartier p π (p*p) a).comp (translate p none) =
      (translate p none).comp (cartier p π (p*p) a) := by
  refine ext (mul_one _ |>.trans (one_mul _).symm) (mul_one _ |>.trans (one_mul _).symm)
    fun k => ?_
  simp only [comp,cartier,translate,offset,Perm.one_apply,one_mul,Raw.shiftBy,reduceCtorEq,ite_false,Nat.cast_zero,neg_zero,mul_zero,
    zero_add,add_zero]

theorem hit_pair (p : ℕ) [Fact p.Prime] (π : Perm J) (i : J) (a : J → ℕ) (h : a i = p*p-1) :
    (cartier p π (p*p) (Raw.reset a i)).comp (translate p (some i)) =
      (translate p (some (π i))).comp (cartier p π (p*p) a) := by
  refine ext (mul_one _ |>.trans (one_mul _).symm) (mul_one _ |>.trans (one_mul _).symm)
    fun k => ?_
  have hp := Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : p.Prime).pos
  simp only [comp,cartier,translate,offset,Perm.one_apply,one_mul,Raw.reset,Raw.shiftBy,
    Option.some.injEq,π.injective.eq_iff]
  by_cases hk : k=i
  · subst k
    simp [h,Nat.cast_sub hp]
    ring
  simp [hk]

end GpFruit.Drift

namespace GpFruit.Stage
open Digits Fiber.Koszul
variable {p : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable [LinearOrder (Option B)] {S D : Stage p B}
variable (hb : 1 ≤ Fintype.card B) (h : Move S D 2 1) (A : Type) [Fintype A]
variable {i : Option B} (hi : i ∉ (∅ : Finset (Option B)))



set_option maxHeartbeats 800000 in
theorem pair_idle (a : Darts (p*p) (∅:Finset (Option B))) (ha : Grid.digits a.val i + 1 < p*p) :
    (spreadPair hb h A (card_empty) (next hi (p*p) a)).comp (modelLane A hb S (show 0+1 ≤ Fintype.card B+1 by omega) (some i)) =
      (spreadPair hb h A (card_empty) a).comp (modelLane A hb S (show 0+1 ≤ Fintype.card B+1 by omega) none) := by
  unfold modelLane spreadPair
  rw [combine_boards (pairVar hb h (card_empty) (next hi (p*p) a)) (modelLane_var hb S (show 0+1 ≤ Fintype.card B+1 by omega) (some i))
      (spreadDown hb h A _ _),
    combine_boards (pairVar hb h (card_empty) a) (modelLane_var hb S (show 0+1 ≤ Fintype.card B+1 by omega) none)
      (spreadDown hb h A _ _)]
  refine Stage.compare A hb D (available (I:=(∅:Finset (Option B))) card_empty) ?_ ?_
  · rw [next_up hi a ha]
    exact Drift.idle_pair _ _ _ _
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,pairRead,pairRead,step_read,step_read,next_up hi a ha]
  exact route_up h (dart_legal a) i ha _ (read_live hb S _ x)

set_option maxHeartbeats 800000 in
theorem pair_up (a : Darts (p*p) (larger i ∅)) :
    (spreadPair hb h A (card_empty) (next hi (p*p) (forget i ∅ a))).comp (modelLane A hb S (show 0+1 ≤ Fintype.card B+1 by omega) (some i)) =
      (lane A hb D (show 0+1 ≤ Fintype.card B+1 by omega) (some i)).comp (spreadPair hb h A ((larger_card hi).trans (congrArg Nat.succ card_empty)) a) := by
  unfold lane modelLane spreadPair
  rw [combine_boards (pairVar hb h (card_empty) (next hi (p*p) (forget i ∅ a)))
      (modelLane_var hb S (show 0+1 ≤ Fintype.card B+1 by omega) (some i)) (spreadDown hb h A _ _),
    combine_boards (lane_var hb D (show 0+1 ≤ Fintype.card B+1 by omega) (some i)) (pairVar hb h ((larger_card hi).trans (congrArg Nat.succ card_empty)) a)
      (Down.positive _)]
  refine Stage.compare A hb D (available (I:=(∅:Finset (Option B))) card_empty) ?_ ?_
  · rw [next_reset hi _ (forget_max a)]
    exact Drift.hit_pair _ _ _ _ (forget_max a)
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,pairRead,step_read,correctedStep_read,pairRead,next_reset hi _ (forget_max a)]
  exact route_hit h (fun j => (a.val j).isLt) i (forget_max a) _ (read_live hb S _ x)

set_option maxHeartbeats 800000 in
theorem pair_stay (a : Darts (p*p) (larger i ∅)) :
    (spreadPair hb h A (card_empty) (forget i ∅ a)).comp (modelLane A hb S (show 0+1 ≤ Fintype.card B+1 by omega) none) =
      (lane A hb D (show 0+1 ≤ Fintype.card B+1 by omega) none).comp (spreadPair hb h A ((larger_card hi).trans (congrArg Nat.succ card_empty)) a) := by
  unfold lane modelLane spreadPair
  rw [combine_boards (pairVar hb h (card_empty) (forget i ∅ a)) (modelLane_var hb S (show 0+1 ≤ Fintype.card B+1 by omega) none)
      (spreadDown hb h A _ _),
    combine_boards (lane_var hb D (show 0+1 ≤ Fintype.card B+1 by omega) none) (pairVar hb h ((larger_card hi).trans (congrArg Nat.succ card_empty)) a)
      (Down.positive _)]
  refine Stage.compare A hb D (available (I:=(∅:Finset (Option B))) card_empty)
    (Drift.zero_pair p 1 _) ?_
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,pairRead,step_read,correctedStep_read,pairRead]
  exact route_zero h (fun j => (a.val j).isLt) i (forget_max a) _ (read_live hb S _ x)

def convertOne (i : Option B) : Maps p A B 1 1 :=
  blend S.scalar 1 (larger i ∅)
    (spreadPair hb h A ((larger_card (notMem_empty i)).trans (congrArg Nat.succ card_empty)))

lemma convert_edge (i : Option B) (x : Sheet p A B 1) :
    convertRows hb h A (modelDiff A hb S 0 i x) =
      diff A hb D 0 i (convertOne hb h A i x) := by
  have ht : 0+1 ≤ Fintype.card B+1 := by omega
  have hi := notMem_empty i
  have ht' : (larger i ∅).card = 1 := (larger_card hi).trans (congrArg Nat.succ card_empty)
  have he := Digits.carry S.scalar 1 hi
    (fun a => spreadPair hb h A card_empty a (modelLane A hb S ht (some i) x))
    (fun a => spreadPair hb h A card_empty a (modelLane A hb S ht none x))
    (fun a => lane A hb D ht (some i) (spreadPair hb h A ht' a x))
    (fun a => lane A hb D ht none (spreadPair hb h A ht' a x))
    (fun a ha => DFunLike.congr_fun (pair_idle hb h A hi a ha) x)
    (fun a => DFunLike.congr_fun (pair_up hb h A hi a) x)
    (fun a => DFunLike.congr_fun (pair_stay hb h A hi a) x)
  rw [convertRows,convertOne,diff_apply A hb D ht,h.square_scalar,modelDiff_apply A hb S ht]
  simp only [send_one,parity,filter_empty,card_empty,pow_zero,one_smul,blend,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul,
    map_sub,smul_sub,sum_sub_distrib,smul_sum] at he ⊢
  simp only [smul_smul] at he ⊢
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he

variable {A} {d k : ℕ}

lemma convert_project (e : A ≃ Fin d ⊕ Fin k) (x : Sheet p A B 0) :
    project e p B 0 (convertRows hb h A x) =
    convertRows hb h A (project e p B 0 x) := by
  simp only [project,Nuclear.average_apply,acting_apply,convert_comm,map_smul,map_sum]


end GpFruit.Stage
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GaugeBlend
section
/- The shared-variable tensor product at the bottom. -/
open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Silent.Tate
variable {p : ℕ} [Fact p.Prime] {A B : Type} [Fintype A] [Fintype B]
variable {π : Perm (Option B)} {q : ℂ_[p]} {a : Option B → ℂ_[p]}
variable {L : Operator p (Option B) (Option B)}

def mix (x : Family p A B) := diagonal (Rank.Tensor.combine 1 x)

lemma mix_common (π : Perm (Option B)) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U : A → Operator p (Option B) (Option B)) (e : A → Option B) :
    common 1 π hq ha U (basis p e 0) = mix (fun i => U i (basis p (e i) 0)) := by
  rw [common,branch_constant]
  rfl

lemma mix_apply (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hl : Semilinear L π q a)
    (x : Family p A B) :
    cross A π hq ha L (mix x) = mix (fun i => L (x i)) := by
  let U (i : A) := branch π hq ha (fun _ : Option B => x i)
  have hu (i) : Semilinear (U i) π q a := branch_semilinear _ _ _ _
  let e := fun _ : A => (none : Option B)
  have he : common 1 π hq ha U (basis p e 0) = mix x := by
    rw [mix_common]
    simp only [U,branch_constant]
  rw [cross_common,← he,← ContinuousLinearMap.comp_apply,
    common_comp 1 1 hq ha (fun _ => hl) hq ha hu,one_mul,mix_common]
  simp only [U,ContinuousLinearMap.comp_apply,branch_constant]

lemma mix_basis (e : A → Option B) (m : (A × Option B) →₀ ℕ) :
    mix (fun i => basis p (e i) (rowExp (1:Perm A) m i)) =
      diagonal (basis p e m) := by
  apply congrArg diagonal
  apply WeightedC0.ext
  intro y
  exact (Factors.one (p:=p) (e,m) y).symm

lemma mix_onto [Nonempty A] (e : A → Option B) (m : Option B →₀ ℕ) :
    ∃ x : Family p A B, (∀ i, ‖x i‖ ≤ 1) ∧ mix x = basis p e m := by
  obtain ⟨i⟩ := ‹Nonempty A›
  refine ⟨fun j => basis p (e j) (rowExp (1:Perm A) (m.mapDomain (Prod.mk i)) j),
    fun j => (basis_norm _ _).le,?_⟩
  rw [mix_basis,← rename_basis,diagonal_section]

lemma mix_zero [Nonempty A] : mix (fun _ : A => (0 : Coeffs p (Option B) (Option B))) = 0 := by
  have he : Rank.Tensor.combine (1:Perm A) (fun _ => (0 : Coeffs p (Option B) (Option B))) = 0 := by
    apply WeightedC0.ext
    rintro ⟨e,m⟩
    change ∏ i : A, (0:Coeffs p (Option B) (Option B)) (e i,rowExp (1:Perm A) m i) = 0
    simp
  rw [mix,he,map_zero]

lemma mix_project (x y : Family p A B)
    (h : ∀ i, ∃ z, x i - y i = columnBoundary p B z) :
    Fiber.Shell.P p A none (mix x) = Fiber.Shell.P p A none (mix y) := by
  letI := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  rw [← sub_eq_zero,← map_sub,Fiber.Shell.P_zero]
  apply Fiber.Shell.W_rel
  rw [← shift_zero (mix x - mix y)]
  refine change_all x y h ?_ _
  intro i z
  rw [rowBoundary_eq]
  exact Fiber.Shell.insert_mem _ _

lemma product_close {κ : ℝ} (hk : 0 ≤ κ) (s : Finset A) (f g : A → ℂ_[p])
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (h : ∀ i, ‖f i - g i‖ ≤ κ) : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ κ := by
  induction s using Finset.induction with
  | empty => rw [prod_empty,prod_empty,sub_self,norm_zero]; exact hk
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,← sub_add_sub_cancel _ (f a * ∏ i ∈ s, g i),
      ← mul_sub,← sub_mul]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul,norm_mul,norm_prod]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (hf a)).trans ih)
      ((mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => hg i))).trans (h a))

lemma mix_close {κ : ℝ} (hk : 0 ≤ κ) {x y : Family p A B}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (he : ∀ i, ‖x i - y i‖ ≤ κ) :
    ‖mix x - mix y‖ ≤ κ := by
  rw [mix,mix,← map_sub]
  apply (WeightedC0.norm_le_iff hk).mpr
  rintro ⟨e,n⟩
  rw [PosReal.one_val,mul_one]
  apply diagonal_le hk
  intro m _
  let v := rowExp (1:Perm A) m
  change ‖(∏ i, x i (e i,v i)) - ∏ i, y i (e i,v i)‖ ≤ _
  exact product_close hk _ _ _
    (fun i => (Rank.Tate.term_norm _ _).trans (hx i))
    (fun i => (Rank.Tate.term_norm _ _).trans (hy i))
    (fun i => (Rank.Tate.term_norm (x i - y i) (e i,v i)).trans (he i))

end GpFruit.Silent.Tate


namespace GpFruit.Stage
open Silent.Tate (mix mix_close mix_project mix_onto mix_zero)
open Raw.Canonical.Gauge (err err_lt err_pos pair approximate_pair)
open Digits
variable {p : ℕ} [Fact p.Prime] {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
variable {S D : Stage p B}
variable (hb : 1 ≤ Fintype.card B) (h : Move S D 2 1)

abbrev Dart (p : ℕ) (B : Type) := Darts (p*p) (∅ : Finset (Option B))

def blank (p : ℕ) [Fact p.Prime] (B : Type) : Dart p B :=
  ⟨fun _ => ⟨0,Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : p.Prime).pos⟩,
    fun _ h => (notMem_empty _ h).elim⟩

lemma blank_iff (a : Dart p B) : Grid.digits a.val = 0 ↔ a = blank p B := by
  constructor
  · intro he
    exact Subtype.ext (funext fun i => Fin.ext (congrFun he i))
  rintro rfl
  rfl

def startBack (hb : 1 ≤ Fintype.card B) (S : Stage p B) :=
  Rank.Tate.extend (panel hb S 0 (Nat.zero_le _)).split.back

lemma read_inverse (S : Stage p B) (x : Free p B 0) :
    read hb S 0 (Nat.zero_le _) (startBack hb S (read hb S 0 (Nat.zero_le _) x)) =
      read hb S 0 (Nat.zero_le _) x := read_fixed hb S _ _ (read_live hb S _ _)

lemma read_unit (S : Stage p B) {x : Free p B 0} (hn : ‖x‖ ≤ 1) :
    ‖read hb S 0 (Nat.zero_le _) x‖ ≤ 1 :=
  ((read hb S 0 (Nat.zero_le _)).le_opNorm _).trans
    (mul_le_one₀ (Rank.Tate.norm_extend _) (norm_nonneg _) hn)

abbrev firstBoard (a : Dart p B) := pairBoard hb h card_empty a

lemma one_approx (x : Free p B 0) (hn : ‖x‖ ≤ 1) :
    ∃ y : Free p B 0, ∀ a : Dart p B,
      ‖read hb D 0 (Nat.zero_le _) ((firstBoard hb h a).base y) -
        read hb D 0 (Nat.zero_le _) (if a = blank p B then x else 0)‖ ≤ err p := by
  let z := read hb D 0 (Nat.zero_le _) x
  have hz : ‖D.encode 0 z‖ ≤ 1 := ((D.encode 0).le_opNorm _).trans
    (mul_le_one₀ (D.encode_norm 0) (norm_nonneg _) (read_unit hb D hn))
  obtain ⟨v,hv,he⟩ := approximate_pair S.coeff (D.encode_live 0 z) hz
  refine ⟨startBack hb S (Float.proj S.chart 0 v),fun a => ?_⟩
  have hh := he (Grid.digits a.val) (fun i => (a.val i).isLt)
  simp only [blank_iff] at hh
  have hh' := ((D.decode 0).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (D.decode_norm 0)).trans hh)
  rw [map_sub,apply_ite (D.decode 0),map_zero,D.decode_encode (read_live hb D _ x)] at hh'
  rw [firstBoard,pairRead,startBack,read_fixed hb S _ _ (Float.projected _ _ _),
    route_apply h (Raw.Canonical.Gauge.legal_zero (a:=Grid.digits a.val) (fun j => (a.val j).isLt)) hv,apply_ite (read hb D 0 _),map_zero]
  exact hh'

lemma small_lift (D : Stage p B) (x y : Free p B 0) (hn : ‖x‖ ≤ 1)
    (hxy : ‖read hb D 0 (Nat.zero_le _) y - read hb D 0 (Nat.zero_le _) x‖ ≤ err p) :
    ∃ z : Free p B 0, read hb D 0 (Nat.zero_le _) y = read hb D 0 (Nat.zero_le _) z ∧
      ‖z‖ ≤ 1 ∧ ‖z-x‖ ≤ err p := by
  let L := startBack hb D
  let v := read hb D 0 (Nat.zero_le _) y - read hb D 0 (Nat.zero_le _) x
  have hv : ‖L v‖ ≤ err p := (L.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Rank.Tate.norm_extend _)).trans hxy)
  refine ⟨L v + x,?_,(WeightedC0.norm_add_le_max _ _).trans (max_le
    (hv.trans (err_lt p).le) hn),by rw [add_sub_cancel_right];exact hv⟩
  simp only [v,L,map_add,map_sub,read_inverse,sub_add_cancel]

lemma trim_equal (D : Stage p B) (x y : A → Free p B 0)
    (h : ∀ i, read hb D 0 (Nat.zero_le _) (x i) = read hb D 0 (Nat.zero_le _) (y i)) :
    trim p A B 0 (mix x) = trim p A B 0 (mix y) :=
  mix_project x y (fun i => read_rel hb D _ (h i))

lemma spread_mix (a : Dart p B) (x : A → Free p B 0) :
    spreadPair hb h A card_empty a (mix x) =
    trim p A B 0 (mix (fun i => (firstBoard hb h a).base (x i))) := by
  let f := Drift.cartier p 1 (p*p) (Grid.digits a.val)
  exact congrArg (trim p A B 0)
    (Silent.Tate.mix_apply f.hp f.hd (firstBoard hb h a).base_var x)

lemma approx_spread [Nonempty A] (x : A → Free p B 0) (hn : ∀ i, ‖x i‖ ≤ 1) :
    ∃ y : A → Free p B 0, ∀ a : Dart p B,
      ‖spreadPair hb h A card_empty a (mix y) -
        (if a = blank p B then trim p A B 0 (mix x) else 0)‖ ≤ err p := by
  choose y hy using fun i => one_approx hb h (x i) (hn i)
  refine ⟨y,fun a => ?_⟩
  let w := fun i => if a = blank p B then x i else 0
  have hw (i) : ‖w i‖ ≤ 1 := by
    unfold w
    split
    · exact hn i
    simp
  choose z hz hz' hh using fun i => small_lift hb D (w i) _ (hw i) (hy i a)
  have hm : (if a = blank p B then trim p A B 0 (mix x) else 0) = trim p A B 0 (mix w) := by
    by_cases ha : a = blank p B
    · simp only [w,ha,ite_true]
    simp only [w,ha,ite_false]
    exact ((congrArg (trim p A B 0) (mix_zero (A:=A) (p:=p) (B:=B))).trans (map_zero _)).symm
  rw [spread_mix,trim_equal hb D _ z hz,hm]
  erw [← map_sub (trim p A B 0)]
  exact ((trim p A B 0).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (trim_norm _ _ _ _)).trans
      (mix_close (err_pos p).le hz' hw hh))


variable [LinearOrder (Option B)] [Nonempty A]

lemma weighted_close {I K : Type} [Fintype I] [DecidableEq I] (f : I → ℂ_[p]) (i : I)
    (T : Raw.Space p K) (U : I → Raw.Space p K) (hf : f i = 1) (hn : ∀ a, ‖f a‖ ≤ 1)
    (hy : ∀ a, ‖U a - (if a = i then T else 0)‖ ≤ err p) :
    ‖(∑ a, f a • U a) - T‖ ≤ err p := by
  have hg : (∑ a : I, f a • (if a = i then T else 0)) = T := by
    rw [sum_eq_single i]
    · rw [if_pos rfl,hf,one_smul]
    · intro a _ ha; rw [if_neg ha,smul_zero]
    · simp
  change ‖(∑ a : I, f a • U a) - T‖ ≤ _
  rw [← hg,← sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (err_pos p).le
  intro a _
  rw [← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hn a)).trans (hy a)

lemma blank_unit (S : Stage p B) :
    Digits.ink S.scalar 1 ∅ (Grid.digits (blank p B).val) = 1 := by
  change Digits.ink S.scalar 1 ∅ 0 = 1
  rw [Digits.ink,twist_one]
  simp

lemma blend_estimate {K J : Type} [Fintype J] [LinearOrder J] {q : ℕ}
    (β : J → ℂ_[p]) (hβ : ∀ i, ‖β i‖ ≤ 1) (I : Finset J)
    (T : Raw.Space p K) (U : Darts q I → Raw.Space p K) (i : Darts q I)
    (hi : Digits.ink β 1 I (Grid.digits i.val) = 1)
    (hy : ∀ a, ‖U a - (if a = i then T else 0)‖ ≤ err p) :
    ‖blend β 1 I U - T‖ ≤ err p :=
  weighted_close (fun a : Darts q I => Digits.ink β 1 I (Grid.digits a.val)) i T U hi
    (fun a => norm_ink hβ 1 I (Grid.digits a.val)) hy

omit [Nonempty A] in
lemma blend_close (S : Stage p B) (T : Sheet p A B 0)
    (U : Dart p B → Sheet p A B 0)
    (hy : ∀ a, ‖U a - (if a = blank p B then T else 0)‖ ≤ err p) :
    ‖blend S.scalar 1 ∅ U - T‖ ≤ err p := by
  refine blend_estimate (K:=Tiles A B 0) S.scalar S.scalar_le ∅ T U (blank p B) (blank_unit S) ?_
  intro a
  by_cases h : a = blank p B
  · simpa only [h,ite_true] using hy a
  simpa only [h,ite_false] using hy a

omit [Nonempty A] in
lemma convert_apply (x : Sheet p A B 0) :
    convertRows hb h A x = blend S.scalar 1 ∅
      (fun a => spreadPair hb h A card_empty a x) := by
  simp only [convertRows,blend,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]

lemma approx_convert (i : Tiles A B 0) :
    ∃ y : Sheet p A B 0,
      ‖convertRows hb h A y - trim p A B 0 (Rank.Tate.basis p i)‖ ≤ err p := by
  obtain ⟨x,hx,he⟩ := mix_onto (p:=p) (show A → Option B from i.1) i.2
  obtain ⟨y,hy⟩ := approx_spread hb h x hx
  let T := trim p A B 0 (mix x)
  refine ⟨mix y,?_⟩
  have he' : trim p A B 0 (Rank.Tate.basis p i) = T := congrArg (trim p A B 0) he.symm
  let Y : Sheet p A B 0 := mix y
  change ‖convertRows hb h A Y - _‖ ≤ _
  rw [he',convert_apply]
  exact blend_close S T _ hy

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]

lemma convert_rank (F : Sheet p A B 0 →L[ℂ_[p]] V) {n : ℕ}
    (ht : ∀ x, F (trim p A B 0 x) = F x)
    (hr : Nuclear.Within (F.comp (convertRows hb h A)).toLinearMap.range n) :
    Nuclear.Within F.toLinearMap.range n := by
  let Z := (F.comp (convertRows hb h A)).toLinearMap.range
  have hz : FiniteDimensional ℂ_[p] Z := hr.1
  have hc := Z.isClosed_of_finiteDimensional
  choose u hu using fun i : Tiles A B 0 => approx_convert hb h i
  let d := fun i => trim p A B 0 (Rank.Tate.basis p i) - convertRows hb h A (u i)
  have hd (i) : ‖d i‖ ≤ err p * PosReal.one.val := by
    unfold d
    rw [norm_sub_rev,PosReal.one_val,mul_one]
    exact hu i
  let D₀ : Maps p A B 0 0 := WeightedC0.mkCLM d _ (err_pos p).le hd
  have hn : ‖D₀‖ < 1 := (WeightedC0.norm_mkCLM_le d _ (err_pos p).le hd).trans_lt (err_lt p)
  let E := 1 - D₀
  have hm (i : Tiles A B 0) : F (E (Rank.Tate.basis p i)) ∈ Z := by
    have he : D₀ (Rank.Tate.basis p i) = d i := mk_points _ _ _ _
    refine ⟨u i,?_⟩
    change F (convertRows hb h A (u i)) = F (Rank.Tate.basis p i - D₀ (Rank.Tate.basis p i))
    rw [he]
    unfold d
    rw [map_sub,map_sub,ht,sub_sub_cancel]
  have hm' (x : Sheet p A B 0) : F (E x) ∈ Z := by
    have hs := (hasSum_points x).map (F.comp E) (F.comp E).continuous
    apply hc.mem_of_tendsto hs
    exact Filter.Eventually.of_forall fun s => Z.sum_mem fun i _ => by
      change F (E (x i • Rank.Tate.basis p i)) ∈ Z
      rw [map_smul,map_smul]
      exact Z.smul_mem _ (hm i)
  apply hr.sub
  rintro _ ⟨x,rfl⟩
  obtain ⟨w,hw⟩ := isUnit_one_sub_of_norm_lt_one hn
  have he : E ((↑w⁻¹ : Maps p A B 0 0) x) = x := by
    rw [show E = ↑w from hw.symm,← ContinuousLinearMap.mul_apply,Units.mul_inv]
    rfl
  rw [← he]
  exact hm' _

end GpFruit.Stage
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Peak
section
/- LiftCycle -/
section
-- Local deletion argument builds on DswStepPerturbedSawinSum/Charges and Powers
-- by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Module GammaDwork Finset
open scoped Classical
namespace GpFruit.Nuclear
variable {p : ℕ} [Fact p.Prime] {R : ℝ} {z : ℂ_[p]}

namespace PeriodComplex
variable {P M L Q : PeriodComplex p}

lemma Deletion.cycle (D : Deletion P M L Q) (hq : Q.Killed R id)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R)
    (x : P.even.space) (hx : Root P.even.op z x) (hd : P.chain.d x = 0) :
    ∃ u : L.even.space, Root L.even.op z u ∧ L.chain.d u = 0 ∧
      ∃ v, x = D.retract.f (D.left.chain.f u) + P.chain.e v := by
  let i := D.left.localize z
  let j := D.right.localize z
  have hi : Function.Injective i.g := Block.mapRoot_injective _ D.left.odd D.injOdd
  have hj : Function.Surjective j.g := Block.mapRoot_surjective hz _ D.right.odd D.surjOdd
  have hk : ∀ a, j.f a = 0 → ∃ b, i.f b = a :=
    fun a ha => Block.mapRoot_lift hz _ D.left.even a (D.kerEven _ (congrArg Subtype.val ha))
  let a := (D.diagonal.localize z).f ⟨x,hx⟩
  have ha : (M.localChain z).d a = 0 := by
    dsimp only [a]
    rw [(D.diagonal.localize z).df]
    exact (congrArg _ (show (P.localChain z).d ⟨x,hx⟩ = 0 from Subtype.ext hd)).trans
      (map_zero _)
  obtain ⟨b,hb⟩ := hq.local_exact hz ht (j.f a) (by rw [j.df,ha,map_zero])
  obtain ⟨v,rfl⟩ := hj b
  obtain ⟨u,hu⟩ := hk (a - (M.localChain z).e v) (by rw [map_sub,← j.eg,hb,sub_self])
  have hd' : (L.localChain z).d u = 0 := by
    apply hi
    rw [← i.df,hu,map_sub,ha,(M.localChain z).de,sub_zero,map_zero]
  refine ⟨u,u.property,congrArg Subtype.val hd',D.retract.g v,?_⟩
  have he : D.left.chain.f u.val = D.diagonal.chain.f x - M.chain.e v.val :=
    congrArg Subtype.val hu
  rw [he,map_sub,D.splitEven,D.retract.eg,sub_add_cancel]

theorem Deletion.total_killed (D : Deletion P M L Q)
    (A : Bottom L) (B : Bottom P) (hl : L.Killed R A.positive) (hq : Q.Killed R id)
    (hb : ∀ x, B.inc (B.drop (D.retract.f (D.left.chain.f (A.inc x)))) =
      D.retract.f (D.left.chain.f (A.inc x)))
    (he : ∀ v, ∃ w, B.drop (P.chain.e v) = B.D w) :
    P.Killed R B.positive := by
  intro z hz ht x hx hd
  obtain ⟨u,hu,hdu,v,hv⟩ := D.cycle hq hz ht x hx hd
  obtain ⟨a,ha⟩ := hl z hz ht u hu hdu
  have h1 : u = L.chain.e a + A.inc (A.drop u) :=
    (sub_eq_iff_eq_add.mp ha.symm)
  let c := D.retract.g (D.left.chain.g a) + v
  have h2 : x = D.retract.f (D.left.chain.f (A.inc (A.drop u))) + P.chain.e c := by
    conv_lhs => rw [hv,h1,map_add,map_add,← D.left.chain.eg,← D.retract.eg]
    dsimp [c]
    rw [map_add]
    abel
  obtain ⟨w,hw⟩ := he c
  obtain ⟨b,hb'⟩ := B.boundary w
  refine ⟨c-b,?_⟩
  rw [Bottom.positive,h2,map_add B.drop,map_add B.inc,hb,hw,map_sub,hb']
  abel

end PeriodComplex

lemma total_pieces {X : Type} [AddCommGroup X] [Module ℂ_[p] X] [FiniteDimensional ℂ_[p] X]
    (T : Module.End ℂ_[p] X) (s : Finset ℂ_[p]) (m : ℂ_[p] → ℕ)
    (hw : ∀ z ∈ s, Witness T z (m z)) :
    ∑ z ∈ s, m z ≤ finrank ℂ_[p] (pieces T s) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert z s hz ih =>
    obtain ⟨W,hf,_,hle,hm⟩ := hw z (mem_insert_self _ _)
    have hd := (separate_pieces (T:=T) hz).mono_left hle
    have hs := Submodule.finrank_sup_add_finrank_inf_eq W (pieces T s)
    rw [hd.eq_bot,finrank_bot,add_zero] at hs
    rw [sum_insert hz]
    refine (Nat.add_le_add hm (ih fun w h => hw w (mem_insert_of_mem h))).trans ?_
    rw [← hs]
    apply Submodule.finrank_mono
    unfold pieces
    rw [Finset.sup_insert]
    exact sup_le_sup hle le_rfl
end Nuclear
end GpFruit
end
end

/- GradedMass -/
section
-- Local deletion argument builds on DswStepPerturbedSawinSum/Charges and Powers
-- by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Module GammaDwork Finset
open scoped Classical
namespace GpFruit.Nuclear
variable {p : ℕ} [Fact p.Prime] {R : ℝ} {z : ℂ_[p]}

namespace Graded
open Block
variable {ι : Type} [Fintype ι] (C : Graded p ι) (o : ι)

lemma bottom_closed :
    (C.bottom o).kernel ≤ (C.bottom o).kernel.comap (C.bottom o).zero.op.toLinearMap := by
  let B := C.bottom o
  have hc : IsClosed (B.kernel : Set B.zero.space) := isClosed_closure
  apply (B.D.range ⊔ B.W).topologicalClosure_minimal _
    (hc.preimage B.zero.op.continuous)
  apply sup_le
  · rintro _ ⟨v,rfl⟩
    change B.zero.op (B.D v) ∈ B.kernel
    rw [← B.chain]
    exact subset_closure (show B.D (B.one.op v) ∈ B.D.range ⊔ B.W from
      Submodule.mem_sup_left ⟨_,rfl⟩)
  intro x hx
  change B.zero.op x ∈ B.kernel
  have he : B.projector (B.zero.op x) = 0 := by rw [B.equivariant,B.kill _ hx,map_zero]
  exact subset_closure (show B.zero.op x ∈ B.D.range ⊔ B.W from Submodule.mem_sup_right he)

lemma drop_boundary (v : C.folded.odd.space) :
    ∃ w, (C.bottom o).drop (C.folded.chain.e v) = (C.bottom o).D w :=
  ⟨pull C.O o v, pull_assemble C.O C.E (Equiv.refl _) C.e o v⟩

def endOp := (C.bottom o).kernel.mapQ (C.bottom o).kernel
  (C.bottom o).zero.op.toLinearMap (C.bottom_closed o)

lemma bottom_witness (hk : C.folded.Killed R (C.bottom o).positive)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    Witness (C.endOp o) z (C.folded.localChain z).hdim :=
  (C.bottom o).witness (C.endOp o) (fun _ => rfl) hk hz ht

lemma sum_hdim {N : ℕ} (hk : C.folded.Killed R (C.bottom o).positive)
    (hw : Within (⊤ : Submodule ℂ_[p] (C.bottom o).space) N)
    (s : Finset ℂ_[p]) (hs : ∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * R) :
    (∑ z ∈ s, (C.folded.localChain z).hdim) ≤ N := by
  obtain ⟨hf,hn⟩ := hw
  let : FiniteDimensional ℂ_[p] (C.bottom o).space :=
    FiniteDimensional.of_injective (LinearMap.id.codRestrict
      (⊤ : Submodule ℂ_[p] (C.bottom o).space) (fun _ => Submodule.mem_top))
        (fun _ _ h => congrArg Subtype.val h)
  exact (total_pieces (C.endOp o) s _ (fun z hz =>
    C.bottom_witness o hk (hs z hz).1 (hs z hz).2)).trans
      ((Submodule.finrank_mono le_top).trans hn)

end Graded

namespace Cube.Data
open Equiv Block Levels GpFruit.Rank.Tate
variable {J : Type} [Fintype J] [LinearOrder J] {X : ℕ → Type} (C : Data p J X)

lemma bottom_support (m : ℕ) (j : J)
    (x : Ball p (Marked J X false 0)) :
    let y := C.evenMerge m (push (C.L evenDeg) 0 x,0) j
    push (C.W evenDeg) 0 (pull (C.W evenDeg) 0 y) = y := by
  intro y
  apply by_components (C.W evenDeg)
  intro i
  by_cases hi : i = 0
  · subst i
    exact pull_push _ _ _
  rw [pull_push_other _ (Ne.symm hi)]
  dsimp only [y,evenMerge]
  rw [merge_left]
  erw [pull_push_other (C.L evenDeg) (Ne.symm hi),map_zero]

lemma embed_bottom (j : J) (x : (C.left.bottom 0).zero.space) :
    let D := C.partition.deletion j
    let B := C.total.bottom 0
    B.inc (B.drop (D.retract.f (D.left.chain.f ((C.left.bottom 0).inc x)))) =
      D.retract.f (D.left.chain.f ((C.left.bottom 0).inc x)) := by
  let y := C.partition.even ((C.left.bottom 0).inc x,0)
  let q := Block.coordinates C.π C.total.folded.even
  let B := C.total.bottom 0
  change B.inc (B.drop (q (q.symm y) j)) = q (q.symm y) j
  rw [LinearEquiv.apply_symm_apply]
  exact C.bottom_support (Fintype.card J) j x

lemma kill_rest (j : J) (hr : 0 < R) (hl : C.High false R) (hq : C.High true R) :
    C.total.folded.Killed R (C.total.bottom 0).positive := by
  apply (C.partition.deletion j).total_killed (C.left.bottom 0) (C.total.bottom 0)
    _ _ (C.embed_bottom j) (C.total.drop_boundary 0)
  · exact C.left.even_killed 0 hr ((C.cutLevels false).all_even hr (C.cut_vacant false)
      (fun t => hl t (Nat.zero_le _)))
  · exact C.right.odd_killed hr ((C.cutLevels true).shifted_odd hr (C.cut_vacant true)
      C.cut_zero hq)
end Data
end Cube
end Nuclear
end GpFruit
end
end

/- Ground -/
section
noncomputable section
open GammaDwork Finset Equiv Module
open scoped Classical
namespace GpFruit.Nuclear.Cube
open Flat Rank.Tate Fiber.Koszul
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type}

def origin (J : Type) : Face J 0 := ⟨∅,rfl⟩

omit [Fintype J] [LinearOrder J] in
lemma origin_eq (i : Face J 0) : i = origin J :=
  Subtype.ext (card_eq_zero.mp i.property)

namespace Data
variable (C : Data p J X)

omit [Fintype J] [LinearOrder J] in
lemma put_origin (x : Ball p (Whole J X 0)) :
    put (origin J) (get (origin J) x) = x := by
  apply Flat.ext
  intro j
  rw [origin_eq j,get_put]

lemma project_origin (x : Ball p (X 0)) (hx : C.proj 0 x = 0) :
    C.fullProj 0 (put (origin J) x) = 0 := by
  apply Flat.ext
  intro j
  rw [origin_eq j,project,get_put,hx,map_zero]

lemma edge_origin (i : J) (x : Ball p (X 1)) :
    ∃ u, C.lower 0 u = put (origin J) (C.D 0 i x) := by
  let v (i : J) := above (origin J) i (notMem_empty i)
  refine ⟨put (v i) x,?_⟩
  apply Flat.ext
  intro j
  rw [origin_eq j,get_put,lower_apply,sum_eq_single i]
  · rw [edge_out _ _ _ (notMem_empty i)]
    have hh : parity ℂ_[p] i (origin J).val = 1 := by simp [parity,origin]
    rw [hh,one_smul,get_put]
  · intro k _ hk
    have he : v k ≠ v i := by
      intro he
      apply hk
      have he' := congrArg Subtype.val he
      simpa [v,above_val,origin] using he'
    rw [edge_out _ _ _ (notMem_empty k),get_other he,map_zero,smul_zero]
  · intro hi
    exact (hi (mem_univ _)).elim

abbrev baseK : Submodule ℂ_[p] (Ball p (Whole J X 0)) :=
  coinvariants (C.lower 0).toLinearMap (C.fullProj 0)

lemma baseK_closed : IsClosed (C.baseK : Set (Ball p (Whole J X 0))) := isClosed_closure

abbrev baseSpace := Ball p (Whole J X 0) ⧸ C.baseK

def baseF : Ball p (X 0) →L[ℂ_[p]] C.baseSpace :=
  C.baseK.mkQL.comp (put (origin J))

lemma baseF_onto : Function.Surjective C.baseF := by
  intro y
  obtain ⟨x,rfl⟩ := C.baseK.mkQ_surjective y
  refine ⟨get (origin J) x,?_⟩
  change C.baseK.mkQ (put (origin J) (get (origin J) x)) = _
  rw [put_origin]

lemma baseF_zero (x : Ball p (X 0)) (hx : C.proj 0 x = 0) : C.baseF x = 0 := by
  change C.baseK.mkQ (put (origin J) x) = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine Submodule.le_topologicalClosure _ ?_
  exact Submodule.mem_sup_right (C.project_origin x hx)

lemma baseF_edge (i : J) (x : Ball p (X 1)) : C.baseF (C.D 0 i x) = 0 := by
  change C.baseK.mkQ (put (origin J) (C.D 0 i x)) = 0
  obtain ⟨u,hu⟩ := C.edge_origin i x
  rw [← hu,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine Submodule.le_topologicalClosure _ ?_
  exact Submodule.mem_sup_left ⟨u,rfl⟩

end Data
end GpFruit.Nuclear.Cube

open GammaProg
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate
variable {p d k r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)

lemma of_model_edges (F : Sheet p A B 0 →L[ℂ_[p]] V)
    (hp : ∀ x, project e p B 0 x = 0 → F x = 0)
    (he : ∀ i x, F (modelDiff A hb S 0 i x) = 0) : Witness e hb S S.scalar F := by
  refine ⟨hp,?_⟩
  have hk (x : Sheet p A B 0) : F (trim p A B 0 x) = F x := by
    rw [← sub_eq_zero,← map_sub]
    apply hp
    rw [map_sub,project_trim,sub_self]
  intro i x
  have h := he i x
  rw [modelDiff_apply A hb S (Nat.succ_le_succ (Nat.zero_le _)),map_sub,map_smul] at h
  change F (trim p A B 0 (startM A hb S (some i) x)) -
    S.scalar i • F (trim p A B 0 (startM A hb S none x)) = 0 at h
  rwa [hk,hk,sub_eq_zero] at h

variable [LinearOrder A] [LinearOrder (Option B)] (e' : A ≃ Fin d ⊕ Fin (r-d))

def Past (D : Stage p B) := ∃ S, S.Clear ∧ Move S D 2 1

theorem ground_via (hs : S.Past) (hr : Fintype.card B + 1 ≤ r)
    (C : Data p (Option B) (Letters B A))
    (hp : C.proj 0 = project e' p B 0) (he : C.D 0 = diff A hb S 0)
    {N : ℕ}
    (H : letI := C.baseK_closed
         ∀ T : Stage p B, ∀ F : Sheet p A B 0 →L[ℂ_[p]] C.baseSpace,
      Witness e' hb T T.scalar F → (∀ i, T.scalar i ≠ 0) →
      Nuclear.Within F.toLinearMap.range N) :
    Nuclear.Within (⊤ : Submodule ℂ_[p] C.baseSpace) N := by
  have hc := C.baseK_closed
  have ha := Fintype.card_congr e'
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ha
  letI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T,ht,h⟩ := hs
  rw [← LinearMap.range_eq_top.mpr C.baseF_onto]
  refine convert_rank hb h C.baseF ?_ (H T _ ?_ (fun i =>
    (T.units (padicValSubring p).subtype ht i).ne_zero))
  · intro x
    erw [← sub_eq_zero,← map_sub]
    apply C.baseF_zero
    erw [hp,map_sub,project_trim,sub_self]
  apply of_model_edges
  · intro x hx
    apply C.baseF_zero
    erw [hp,convert_project,hx,map_zero]
    rfl
  intro i x
  change C.baseF (convertRows hb h A (modelDiff A hb T 0 i x)) = 0
  erw [convert_edge,← he]
  exact C.baseF_edge _ _


theorem ground_bound (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B)
    (C : Data p (Option B) (Letters B A))
    (hp : C.proj 0 = project e' p B 0) (he : C.D 0 = diff A hb S 0) :
    Nuclear.Within (⊤ : Submodule ℂ_[p] C.baseSpace)
      (Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  have hc := C.baseK_closed
  exact ground_via hb S e' hs hr C hp he (fun _ _ hw hv => hw.h0 hv hr hd)

theorem positive_bound (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B)
    (C : Data p (Option B) (Letters B A))
    (hp : C.proj 0 = project e' p B 0) (he : C.D 0 = diff A hb S 0)
    {R : ℝ} (hR : 0 < R) (hl : C.High false R) (hq : C.High true R)
    (s : Finset ℂ_[p]) (h : ∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * R) :
    (∑ z ∈ s, (C.total.folded.localChain z).hdim) ≤
      Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1)) :=
  C.total.sum_hdim 0 (C.kill_rest none hR hl hq)
    (ground_bound hb S e' hs hr hd C hp he) s h
end Stage
end GpFruit
end
end

/- GPSubfamily -/
section
-- Adapted from DswStepPerturbedSawinSum/Complete by @xiao-qiu-qiu 10423e4295.

section
open Finset GammaDwork Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Thin.Ordered
open Nuclear.Cube (Integral bottom)
open Nuclear.Cube.Bridge (heights Letters)

def ExactRows : Prop :=
  ∀ {A B J K : Type} [Fintype A] [Fintype B] [Fintype J] [LinearOrder A] [LinearOrder J]
    [DecidableEq B] [Field K] {E : ℕ → Finset B} {α : B → K} {s : B → Kˣ}
    {ι : J ↪ Option B} {D : Model.Arrows E K J} {β : J → K} {ε h : ℕ},
    Fintype.card J = Fintype.card B → 1 ≤ Fintype.card B → Fintype.card B < Fintype.card A →
    h ≤ Fintype.card A - Fintype.card B → ε ≤ 1 → Rank.Line.Nodes α →
    Model.Valid E → Model.Correct E α s ι D → Model.Exact E D β A ε h

variable {p r m d k h t : ℕ} [Fact p.Prime] {A B K : Type} [Field K]
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder A] [LinearOrder (Option B)]
variable (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)

omit [LinearOrder (Option B)] in
include hb in
theorem exact_subfamily {J : Type} [Fintype J] [LinearOrder J]
    (hj : Fintype.card J = Fintype.card B + 1)
    {α : B → K} {s : B → Kˣ} {ι : J ↪ Option B}
    {D : Model.Arrows (Sigil.shelves B) K J} {β : J → K}
    (h : ExactRows) (hr : Fintype.card B < Fintype.card A) (ha : Rank.Line.Nodes α)
    (hc : Model.Correct (Sigil.shelves B) α s ι D) (side : Bool) :
    Nuclear.Cube.Bridge.ExactAt D β A side (Fintype.card A - Fintype.card B) := by
  intro j l hl
  have hv : Model.Valid (Sigil.shelves B) := fun _ _ ht => shelf_legal ht
  have he : bottom side ≤ 1 := by cases side <;> simp [bottom]
  exact h (Nuclear.Cube.Bridge.card_rest hj j) hb hr hl he ha hv
    (Nuclear.Cube.Bridge.correct_restrict hc j)

theorem exact_on (φ : padicValSubring p →+* K) (hc : S.Clear) (h : ExactRows)
    (hr : Fintype.card B < Fintype.card A) (side : Bool) :
    Nuclear.Cube.Bridge.ExactAt (stencil hb S φ) (fun i => (S.units φ hc i:K)) A side (Fintype.card A - Fintype.card B) := by
  exact exact_subfamily hb Fintype.card_option h hr (Fiber.Symbol.alpha_nodes φ S)
    (stencil_correct hb S φ) side

theorem exact_bound (a : Option B ≃ Fin m) (φ : padicValSubring p →+* K)
    (hc : S.Clear) (h : ExactRows) (hr : Fintype.card A = r) (hu : Fintype.card B < r)
    (side : Bool) :
    Nuclear.Cube.Bridge.ExactAt (stencil hb S φ) (fun i => (S.units φ hc i:K)) A side (r-m+1) := by
  have hm := Fintype.card_congr a
  rw [Fintype.card_option,Fintype.card_fin] at hm
  rw [show r-m+1 = Fintype.card A - Fintype.card B by omega]
  exact exact_on hb S φ hc h (by omega) side

omit [LinearOrder A] in
theorem integ : Integral (modelStill e hb S) (heights B A) := edgeIntegral hb S rfl

omit [LinearOrder A] in
theorem adequate (φ : padicValSubring p →+* K) (hc : S.Clear) (H : ℕ) :
    Nuclear.Cube.Bridge.Agree (integ e hb S) φ (stencil hb S φ) (fun i => (S.units φ hc i:K)) H :=
  stage_agree hb S φ rfl _ hc H

theorem symbols (a : Option B ≃ Fin m) (hc : S.Clear) (h : ExactRows)
    (hr : Fintype.card A = r) (hu : Fintype.card B < r) (side : Bool)
    (ht : bottom side ≤ t) (hm : t+1 ≤ Fintype.card (Option B)) :
    (integ e hb S).Symbols side t (r-m+1) :=
  Nuclear.Cube.Bridge.symbols _ Fintype.card_option (adequate e hb S (padicRed p) hc _)
    (exact_bound hb S a (padicRed p) hc h hr hu side) ht hm

end GpFruit.Stage
end
end
/- Complete -/
section
open scoped Classical
namespace GpFruit

theorem ordered_exact : Stage.ExactRows := by
  intro A B J K _ _ _ _ _ _ _ E α s ι D β ε h hj _ hr hh hε ha hE hc
  exact Thin.Ordered.Model.deleted_exact E hE α ha s ι β D hc hj hr.le hε hh
end GpFruit
end
end

/- High -/
section
-- Strengthen high_symbols and ride_paid from DswStepPerturbedSawinSum by
-- @xiao-qiu-qiu 10423e4295. Use the full allowed radius at every length.

noncomputable section
open Finset GammaDwork Equiv Module
open scoped Classical
namespace GpFruit
def radius (p s : ℕ) := ((Raw.Canonical.rate p)^(s+2))⁻¹

lemma radius_pos (p s : ℕ) [Fact p.Prime] : 0 < radius p s :=
  inv_pos.mpr (pow_pos (Raw.Canonical.rate_pos p) _)

namespace Nuclear.Cube.Transport
open Rank.Tate
variable {p s t n m : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {side : Bool}
    {C E H : Data p J X} {F G : Transport p J X} {w : Heights X}

theorem Chain.sharp (hc : F.Chain C E) (A : Integral E w)
    (hs : A.Symbols side t (s+1))
    (ht : ∀ I : Finset J, I.card = t+1 → Travel (Raw.Canonical.rate p) (w.h (t+1)) (F.T (t+1) I)) :
    F.High C E side t (radius p s) := by
  obtain ⟨S⟩ := A.contraction hs
  exact hc.high S (A.norm side (t+1)) (A.norm side t) (radius_pos p s)
    ((w.initial J side (t+1) (s+1)).row_bound (F.travel side (t+1) ht)
      (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le (radius_pos p s)
      (mul_inv_cancel₀ (pow_pos (Raw.Canonical.rate_pos p) (s+2)).ne').le)

lemma High.concat {r : ℝ} (f : F.High C E side t (r^n)) (g : G.High E H side t (r^m)) :
    (F.comp G).High C H side t (r^(n+m)) := by
  unfold High
  have he : 1/r^(n+m) = 1/r^m * (1/r^n) := by
    rw [pow_add,one_div,one_div,one_div,mul_inv,mul_comm]
  rw [cut_comp,cut_comp,he]
  exact g.comp f

lemma closed_high {R : ℝ}
    (h : ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J → F.High C C side t R)
    (hπ : F.π = C.π)
    (ht : ∀ t (I : Finset J), I.card = t → F.T t I = C.T t I) :
    C.High side R := by
  have he : ∀ t, F.cut side t = C.cutOp side t := cut_ext (G := C.action) hπ ht side
  intro t ht' hm
  have hh := h t ht' hm
  unfold High at hh
  rw [he,he] at hh
  exact hh

end Nuclear.Cube.Transport

namespace Stage
open Nuclear.Cube (Data Transport bottom)
variable {p t r n m k d : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder A] [LinearOrder (Option B)]
variable {S D : Stage p B} {π : Perm (Option B)}
variable (e : A ≃ Fin d ⊕ Fin k) (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) (a : Option B ≃ Fin m)

include a in
theorem journey (hr : Fintype.card A = r) (hu : Fintype.card B < r) (side : Bool)
    (h : Steps S D n π) (hc : S.Clear)
    (ht : bottom side ≤ t) (hm : t+1 ≤ Fintype.card (Option B)) :
    (ride hp hb A S D n π).High (still e hb S) (still e hb D) side t (radius p (r-m)^n) := by
  induction h with
  | @unit S D π h =>
    rw [pow_one]
    refine (ride_chain e hp hb (Steps.unit h)).improved (n:=r-m+2) (integ e hb D)
      ?_ (diff_near A hb D) (diff_tilt A hb D (t+1)) (fun _ hi => transfer_cost A hp hb h hi)
    intro k hk
    exact Nuclear.Cube.Bridge.symbols _ Fintype.card_option
      (adequate e hb D (padicRed p) (h.clear hc) k)
      (fun j l hl => exact_bound hb D a (padicRed p) (h.clear hc) ordered_exact hr hu
        side j l (by omega)) ht hm
  | @join S D H π τ n b f g ih iu =>
    let _ : NeZero n := ⟨f.pos.ne'⟩
    let _ : NeZero b := ⟨g.pos.ne'⟩
    rw [ride_comp hp hb f.move g.move]
    exact (ih hc).concat (iu (f.move.clear hc))

include a in
theorem high [NeZero n] (hr : Fintype.card A = r) (hu : Fintype.card B < r) (side : Bool)
    (h : Steps S S n π) (hc : S.Clear) :
    (cube e hp hb h).High side (radius p (r-m)^n) := by
  refine Transport.closed_high (F:=ride hp hb A S S n π) ?_ rfl (fun _ _ _ => rfl)
  intro t ht hm
  exact journey e hp hb a hr hu side h hc ht hm
end Stage
end GpFruit
end
end

/- Peak -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

lemma sign_norm (p : ℕ) [Fact p.Prime] (τ : Perm (Fin (t+1))) (n : ℕ) :
    ‖sign p τ n‖ = 1 := by
  have h : ‖((Perm.sign τ:ℤ):ℂ_[p])‖ = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with h|h <;> simp [h]
  rw [sign,Marked.twist,norm_mul,norm_pow,h,one_pow,one_mul]

lemma sign_ne (p : ℕ) [Fact p.Prime] (τ : Perm (Fin (t+1))) (n : ℕ) :
    sign p τ n ≠ 0 := norm_pos_iff.mp (by rw [sign_norm];norm_num)

def Limited (p b s : ℕ) [Fact p.Prime] (z : ℂ_[p]) := 1 < ‖z‖ * GpFruit.radius p s ^ b

omit [NeZero b] in
lemma Limited.ne {z : ℂ_[p]} (h : Limited p b s z) : z ≠ 0 := by
  rintro rfl
  norm_num [Limited] at h

variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]

omit [LinearOrder (Positions n d)] in
lemma cardPos (hd : d ≤ n) : Fintype.card (Positions n d) = n := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

lemma prior_stage (h : Regular b τ x y) :
    Stage.Past (place h.distinct y 0) := by
  let π := rotate τ
  let k := orderOf π * 2
  have hk : 2 ≤ b*k := by
    have hb := NeZero.pos b
    have hm := orderOf_pos π
    unfold k
    exact (show 2 ≤ orderOf π*2 by omega).trans (Nat.le_mul_of_pos_left _ hb)
  have hm := (place_cycle h.based).move.repeat k
  rw [show rotate τ ^ k = 1 by change π ^ (orderOf π * 2) = 1;rw [pow_mul,pow_orderOf_eq_one,one_pow]] at hm
  let j := b*k-2
  have he : j + 2 = b*k := Nat.sub_add_cancel hk
  refine ⟨place h.distinct y j,place_clear h.distinct h.units j,?_,?_⟩
  · intro i l
    have hv := hm.1 i l
    rw [place_site,Raw.evolve] at hv
    rw [place_site,Raw.evolve,show (place h.distinct y j).coeff = Raw.evolve (site x) j from rfl,
      Raw.evolve,← pow_mul,← pow_add,he]
    exact hv
  intro i
  rw [show (place h.distinct y j).β i = values y i ^ p^j from rfl,← pow_mul,← pow_add,he]
  have hv := hm.2 i
  rw [place_values] at hv
  rw [place_values]
  exact hv

lemma low_mass (h : Regular b τ x y) (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t))
    (hd : d < t) (hn : t+1 ≤ n)
    (u : Finset ℂ_[p]) (hu : ∀ z ∈ u, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * GpFruit.radius p (n-(t+1))^b) :
    (∑ z ∈ u, ((period n d hp ht h).localChain z).hdim) ≤ Ranks.row (t+1) d (n-(t+1)) := by
  let C := Stage.cube (Equiv.refl (Positions n d)) hp ht (place_cycle h.based)
  have hc := place_clear h.distinct h.units 0
  have ha := Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin t)) = t+1 by simp)
  have hh (side) : C.High side (GpFruit.radius p (n-(t+1))^b) :=
    Stage.high _ hp ht ha (cardPos (show d ≤ n by omega)) (by simpa using hn)
      side (place_cycle h.based) hc
  have h0 := Stage.positive_bound ht (place h.distinct y 0)
    (r:=n) (d:=d) (Equiv.refl (Positions n d)) (prior_stage h) (by simpa) (by simpa) C rfl rfl
    (pow_pos (GpFruit.radius_pos _ _) _) (hh false) (hh true) u hu
  rw [Fintype.card_fin] at h0
  exact h0

theorem low_plus (h : Regular b τ x y) (hp : 2 ≤ p)
    (hd : d < t) (hn : t+1 ≤ n)
    (u : Finset ℂ_[p]) (hu : ∀ z ∈ u, Limited p b (n-(t+1)) z)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd₀ : PowerData (signal b n d τ x y) r a c)
    (hr : u ⊆ r) : (∑ z ∈ u,a z) ≤ Ranks.row (t+1) d (n-(t+1)) := by
  have ht : 1 ≤ Fintype.card (Fin t) := by rw [Fintype.card_fin];omega
  let f (z : ℂ_[p]) := z⁻¹ * sign p τ n
  have hf : Function.Injective f := fun _ _ hij =>
    inv_injective (mul_right_cancel₀ (sign_ne p τ n) hij)
  have hl : ∀ z ∈ u.image f, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * GpFruit.radius p (n-(t+1))^b := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    refine ⟨mul_ne_zero (inv_ne_zero (hu w hw).ne) (sign_ne _ _ _),?_⟩
    unfold f
    rw [norm_inv,norm_mul,norm_inv,sign_norm,mul_one,inv_inv]
    exact hu w hw
  have hm := low_mass (d:=d) h hp ht hd hn _ hl
  rw [sum_image hf.injOn] at hm
  refine le_trans (sum_le_sum fun z hz => ?_) hm
  rw [((signed h hp ht hd (by omega : d < n)).orders hd₀ (hr hz)).1,scale_dim,scale_dim]
  exact (period n d hp ht h).local_euler (mul_ne_zero (inv_ne_zero (hu z hz).ne) (sign_ne _ _ _))
end Labels
end GammaProg
end
end

end
