import Conjectures.Goldbach.DswStepGammaProgression.Squeeze

/- Stairs -/
section
noncomputable section
open Finset GammaDwork GpFruit GpFruit.Rank GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Stairs
variable {p : ℕ} [Fact p.Prime] {I J K L : Type} {g : I → ℕ} {v : J → ℕ} {u : K → ℕ}
open Tate
abbrev Map (p : ℕ) [Fact p.Prime] (I J : Type) := Lattice p I →ₗ[padicValSubring p] Lattice p J

def Low (g : I → ℕ) (n : ℕ) (x : Lattice p I) := ∀ i, n ≤ g i → x i = 0
def Filtered (g : I → ℕ) (v : J → ℕ) (A : Map p I J) :=
  ∀ n x, Low g n x → Low v n (A x)
def Tight (g : I → ℕ) (A : Map p I I) := ∀ n x, Low g (n+1) x → Low g n (x - A x)

variable {n : ℕ} {x y : Lattice p I}

lemma low_null (hx : Low g 0 x) : x = 0 := by
  apply Finsupp.ext
  intro i
  exact hx i (Nat.zero_le _)

lemma low_zero (n : ℕ) : Low g n (0:Lattice p I) := fun _ _ => rfl

lemma Low.add (hx : Low g n x) (hy : Low g n y) : Low g n (x + y) := by
  intro i hi
  rw [Finsupp.add_apply,hx i hi,hy i hi,zero_add]

lemma Low.sub (hx : Low g n x) (hy : Low g n y) : Low g n (x - y) := by
  intro i hi
  rw [Finsupp.sub_apply,hx i hi,hy i hi,sub_zero]

lemma Low.succ (hx : Low g n x) : Low g (n+1) x := fun i hi => hx i (by omega)

lemma bound (g : I → ℕ) (x : Lattice p I) : ∃ n, Low g n x := by
  refine ⟨x.support.sup g+1,fun i hi => ?_⟩
  by_contra h
  exact (not_le.mpr hi) (le_sup (f:=g) (Finsupp.mem_support_iff.mpr h))

lemma atom (i : I) : Low g (g i+1) (Finsupp.single i (1:padicValSubring p)) := by
  intro j hj
  rw [Finsupp.single_eq_of_ne (show j ≠ i by rintro rfl;omega)]

lemma Filtered.lower {A : Map p I J} (h : Filtered g v A) : Lower g v A :=
  fun i j hj => h _ _ (atom i) j hj

lemma restrict {A : Map p I J} (h : Lower g v A) : Filtered g v A := by
  intro n x hx j hj
  have he : x = ∑ i ∈ x.support, x i • Finsupp.single i (1:padicValSubring p) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single x).symm
  rw [he,map_sum,Finsupp.finsetSum_apply]
  refine sum_eq_zero fun i hi => ?_
  have hn := Finsupp.mem_support_iff.mp hi
  have hl : g i < v j := lt_of_lt_of_le (lt_of_not_ge fun e => hn (hx i e)) hj
  rw [map_smul,Finsupp.smul_apply,h i j hl,smul_zero]

variable {A : Map p I I}

lemma Tight.onto (h : Tight g A) {W : Submodule (padicValSubring p) (Lattice p I)}
    (hw : ∀ x ∈ W, A x ∈ W) (hx : x ∈ W) (hl : Low g n x) :
    ∃ y, y ∈ W ∧ Low g n y ∧ A y = x := by
  induction n generalizing x with
  | zero =>
    rw [low_null hl]
    exact ⟨0,W.zero_mem,low_zero _,map_zero _⟩
  | succ n ih =>
    obtain ⟨y,hy,hb,he⟩ := ih (W.sub_mem hx (hw x hx)) (h n x hl)
    exact ⟨x+y,W.add_mem hx hy,hl.add hb.succ,by rw [map_add,he,add_sub_cancel]⟩

lemma Tight.null (h : Tight g A) (hx : A x = 0) : x = 0 := by
  obtain ⟨n,hn⟩ := bound g x
  induction n with
  | zero => exact low_null hn
  | succ n ih =>
    have hl := h n x hn
    rw [hx,sub_zero] at hl
    exact ih hl

lemma Tight.bij (h : Tight g A) : Function.Bijective A := by
  constructor
  · intro x y e
    exact sub_eq_zero.mp (h.null (x:=x-y) (by rw [map_sub,e,sub_self]))
  · intro x
    obtain ⟨n,hn⟩ := bound g x
    obtain ⟨y,_,_,hy⟩ := h.onto (W:=⊤) (by simp) (by trivial) hn
    exact ⟨y,hy⟩

def Tight.back (h : Tight g A) : Map p I I := (LinearEquiv.ofBijective A h.bij).symm.toLinearMap

lemma Tight.right (h : Tight g A) (x : Lattice p I) : A (h.back x) = x :=
  (LinearEquiv.ofBijective A h.bij).apply_symm_apply x

lemma Tight.left (h : Tight g A) (x : Lattice p I) : h.back (A x) = x :=
  (LinearEquiv.ofBijective A h.bij).symm_apply_apply x

lemma Tight.filtered (h : Tight g A) : Filtered g g h.back := by
  intro n x hx
  obtain ⟨y,_,hb,hy⟩ := h.onto (W:=⊤) (by simp) (by trivial) hx
  rwa [← hy,h.left]

lemma Tight.stable (h : Tight g A) {W : Submodule (padicValSubring p) (Lattice p I)}
    (hw : ∀ x ∈ W, A x ∈ W) (hx : x ∈ W) : h.back x ∈ W := by
  obtain ⟨n,hn⟩ := bound g x
  obtain ⟨y,hy,_,he⟩ := h.onto hw hx hn
  rwa [← he,h.left]

lemma Filtered.comp {A : Map p I J} {B : Map p J K}
    (hb : Filtered v u B) (ha : Filtered g v A) : Filtered g u (B.comp A) :=
  fun n x hx => hb n _ (ha n x hx)

structure Contraction (g : I → ℕ) (v : J → ℕ) (u : K → ℕ) (D : Map p I J) (E : Map p J K)
    extends Thin.Ordered.SplitAt D E where
  rises : Filtered v g up
  falls : Filtered u v down

theorem correct {D : Map p I J} {E : Map p J K} {h : Map p J I} {k : Map p K J}
    (hd : Filtered g v D) (hh : Filtered v g h) (hk : Filtered u v k)
    (hz : ∀ y, E (D y) = 0) (ht : Tight v (D.comp h + k.comp E)) :
    Nonempty (Contraction g v u D E) := by
  let A := D.comp h + k.comp E
  have hs {x : Lattice p J} (hx : E x = 0) : E (ht.back x) = 0 := by
    apply ht.stable (W:=LinearMap.ker E) _ hx
    intro z he
    change E z = 0 at he
    change E (D (h z) + k (E z)) = 0
    rw [he,map_zero,add_zero,hz]
  let H := h.comp (ht.back.comp (ht.back.comp (D.comp h)))
  refine ⟨⟨⟨H,ht.back.comp k,?_⟩,hh.comp (ht.filtered.comp (ht.filtered.comp
    (hd.comp hh))),ht.filtered.comp hk⟩⟩
  intro y
  let z := ht.back (ht.back (D (h y)))
  have he : E z = 0 := hs (hs (hz _))
  have hu : D (h z) = ht.back (D (h y)) := by
    have hx : D (h z) + k (E z) = ht.back (D (h y)) := ht.right _
    rwa [he,map_zero,add_zero] at hx
  change D (h z) + ht.back (k (E y)) = y
  rw [hu,← map_add]
  exact ht.left y
end Stairs
end GammaProg
end
end

/- Layers -/
section
noncomputable section
open Finset GammaDwork GpFruit GpFruit.Rank GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Stairs
variable {p : ℕ} [Fact p.Prime] {I J K L : Type} {g : I → ℕ} {v : J → ℕ} {u : K → ℕ}
open Tate
open Thin.Ordered Thin.Ordered.Slices
structure Floor (I : Type) where
  height : I → ℕ
  cut : ∀ n, Cut I n
  value : ∀ n i, (cut n).height i = height i

namespace Floor
variable (G : Floor I) (V : Floor J) (U : Floor K) {n : ℕ}

abbrev cell (n : ℕ) := ↥(level (G.cut n).weight n)
abbrev Layers (p : ℕ) [Fact p.Prime] (n : ℕ) := G.cell n → padicValSubring p

def idx (i : G.cell n) : I := i.val.val

lemma inject (n : ℕ) : Function.Injective (G.idx (n:=n)) := by
  intro i j he
  exact Subtype.ext (Subtype.ext he)

lemma hit (i : G.cell n) : G.height (G.idx i) = n := by
  have he := (mem_filter.mp i.property).2
  exact (G.value n _).symm.trans he

lemma covers {i : I} (hi : G.height i = n) : ∃ j : G.cell n, G.idx j = i := by
  have hr : (G.cut n).height i = n := (G.value n i).trans hi
  let t : (G.cut n).low := ⟨i,((G.cut n).mem i).mpr hr.le⟩
  exact ⟨⟨t,mem_filter.mpr ⟨mem_univ _,hr⟩⟩,rfl⟩

def crop (p : ℕ) [Fact p.Prime] (n : ℕ) : Lattice p I →ₗ[padicValSubring p] G.Layers p n where
  toFun x i := x (G.idx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma crop_zero {x : Lattice p I} (h : Low G.height n x) : G.crop p n x = 0 :=
  funext fun i => h _ (G.hit i).ge

lemma drop {x : Lattice p I} (h : Low G.height (n+1) x) (he : G.crop p n x = 0) :
    Low G.height n x := by
  intro i hi
  rcases hi.eq_or_lt with h'|h'
  · obtain ⟨j,rfl⟩ := G.covers h'.symm
    exact congrFun he j
  · exact h i h'

def embed (p : ℕ) [Fact p.Prime] (n : ℕ) : G.Layers p n →ₗ[padicValSubring p] Lattice p I :=
  ∑ j, (Finsupp.lsingle (R:=padicValSubring p) (G.idx j)).comp (LinearMap.proj j)

lemma embed_apply (x : G.Layers p n) (i : I) :
    G.embed p n x i = ∑ j, if i = G.idx j then x j else 0 := by
  rw [embed,LinearMap.sum_apply,Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply,eq_comm]

lemma embed_out (x : G.Layers p n) {i : I} (he : G.height i ≠ n) : G.embed p n x i = 0 := by
  rw [embed_apply]
  exact sum_eq_zero fun j _ => ite_eq_right (show i ≠ G.idx j from
    fun h => he (h.symm ▸ G.hit j))

lemma embed_low (x : G.Layers p n) : Low G.height (n+1) (G.embed p n x) :=
  fun _ hi => G.embed_out x (by omega)

lemma crop_embed (x : G.Layers p n) : G.crop p n (G.embed p n x) = x := by
  funext i
  change G.embed p n x (G.idx i) = _
  rw [embed_apply]
  simp [Function.Injective.eq_iff (G.inject n)]

def top (A : Map p I J) (n : ℕ) :
    G.Layers p n →ₗ[padicValSubring p] V.Layers p n :=
  (V.crop p n).comp (A.comp (G.embed p n))

lemma leading {A : Map p I J} (h : Filtered G.height V.height A)
    {x : Lattice p I} (hx : Low G.height (n+1) x) :
    V.crop p n (A x) = G.top V A n (G.crop p n x) := by
  have hl := G.drop (hx.sub (G.embed_low (G.crop p n x))) (by rw [map_sub,crop_embed,sub_self])
  have ht := V.crop_zero (h n _ hl)
  rw [map_sub,map_sub,sub_eq_zero] at ht
  exact ht

def assemble (f : ∀ n, G.Layers p n →ₗ[padicValSubring p] V.Layers p n) : Map p I J :=
  Finsupp.linearCombination (padicValSubring p) fun i =>
    V.embed p (G.height i) (f _ (G.crop p (G.height i) (Finsupp.single i 1)))

variable (f : ∀ n, G.Layers p n →ₗ[padicValSubring p] V.Layers p n)

lemma column (i : I) : G.assemble V f (Finsupp.single i 1) =
    V.embed p (G.height i) (f _ (G.crop p (G.height i) (Finsupp.single i 1))) := by
  rw [assemble,Finsupp.linearCombination_single,one_smul]

lemma valid : Filtered G.height V.height (G.assemble V f) := by
  apply restrict
  intro i j hj
  rw [column]
  exact V.embed_out _ (ne_of_gt hj)

lemma piece (n : ℕ) (x : Lattice p I) :
    V.crop p n (G.assemble V f x) = f n (G.crop p n x) := by
  suffices (V.crop p n).comp (G.assemble V f) = (f n).comp (G.crop p n) from
    DFunLike.congr_fun this x
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  change V.crop p n (G.assemble V f (Finsupp.single i 1)) = f n (G.crop p n (Finsupp.single i 1))
  rw [column]
  by_cases h : G.height i = n
  · subst n; rw [crop_embed]
  have he : G.crop p n (Finsupp.single i 1) = 0 := by
    funext j
    exact Finsupp.single_eq_of_ne (show G.idx j ≠ i from fun e => h (e ▸ G.hit j))
  rw [he,map_zero]
  funext j
  exact V.embed_out _ (by rw [V.hit]; exact Ne.symm h)

def table (A : Map p I J) (n : ℕ) : Matrix (V.cell n) (G.cell n) (padicValSubring p) :=
  fun j i => A (Finsupp.single (G.idx i) 1) (V.idx j)

lemma table_eq (A : Map p I J) (n : ℕ) :
    (G.table V A n).mulVecLin = G.top V A n := by
  apply LinearMap.ext
  intro x
  funext j
  change _ = A (G.embed p n x) (V.idx j)
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum,embed,LinearMap.sum_apply,map_sum,
    Finsupp.finsetSum_apply]
  refine sum_congr rfl fun i _ => ?_
  change A (Finsupp.single (G.idx i) 1) (V.idx j) * x i =
    A (Finsupp.single (G.idx i) (x i)) (V.idx j)
  have he : Finsupp.single (G.idx i) (x i) =
      x i • Finsupp.single (G.idx i) (1:padicValSubring p) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]

lemma table_red (A : Map p I J) (n : ℕ) :
    red (G.table V A n) = block (G.cut n).weight (V.cut n).weight
      (red ((G.cut n).matrix (V.cut n) A)) n := rfl

variable {G V U} {D : Map p I J} {E : Map p J K}

lemma slice (hd : Filtered G.height V.height D) (he : Filtered V.height U.height E)
    (hz : ∀ x, E (D x) = 0) (hs : (G.cut n).Symbols (V.cut n) (U.cut n) D E) :
    Nonempty (SplitAt (G.top V D n) (V.top U E n)) := by
  have hs' : LinearMap.ker (red (V.table U E n)).mulVecLin ≤
      LinearMap.range (red (G.table V D n)).mulVecLin := by
    rw [table_red,table_red]
    exact hs n le_rfl
  refine split_of_residue _ _ _ _ (residue p _) (residue p _) (residue p _)
    (residue_onto _ _) (residue_onto _ _) residue_ker ?_ ?_ ?_ hs'
  · rw [← G.table_eq]
    exact residue_mul _
  · rw [← V.table_eq]
    exact residue_mul _
  · intro x
    change V.top U E n (V.crop p n (D (G.embed p n x))) = 0
    rw [← V.leading U he (hd _ _ (G.embed_low x)),hz,map_zero]

theorem global (hd : Lower G.height V.height D) (he : Lower V.height U.height E)
    (hz : E.comp D = 0) (hs : ∀ n, (G.cut n).Symbols (V.cut n) (U.cut n) D E) :
    Nonempty (Contraction G.height V.height U.height D E) := by
  have hz' (x) : E (D x) = 0 := DFunLike.congr_fun hz x
  let b := fun n => Classical.choice (slice (restrict hd) (restrict he) hz' (hs n))
  let h := V.assemble G fun n => (b n).up
  let k := U.assemble V fun n => (b n).down
  have hh : Filtered V.height G.height h := V.valid G _
  have hk : Filtered U.height V.height k := U.valid V _
  refine correct (restrict hd) hh hk hz' ?_
  intro n x hx
  have hc : Low V.height (n+1) (D (h x)+k (E x)) :=
    ((restrict hd) _ _ (hh _ _ hx)).add (hk _ _ ((restrict he) _ _ hx))
  apply V.drop (hx.sub hc)
  rw [map_sub,sub_eq_zero,map_add,G.leading V (restrict hd) (hh _ _ hx)]
  dsimp only [h,k]
  rw [piece,piece,V.leading U (restrict he) hx]
  exact ((b n).hom _).symm
end Floor
end GammaProg.Stairs
end
end

/- Extend -/
section
noncomputable section
open Finset GammaDwork GpFruit GpFruit.Rank GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Stairs
variable {p : ℕ} [Fact p.Prime] {I J K L : Type} {g : I → ℕ} {v : J → ℕ} {u : K → ℕ}
open Tate
open GammaProg.Joint GammaProg.Splice GammaProg.Poles
abbrev flat (I : Type) : I → PosReal := fun _ => PosReal.one
namespace Floor
variable (G : Floor I) (V : Floor J) (U : Floor K) {n : ℕ}

def mask (p : ℕ) [Fact p.Prime] (n : ℕ) : Joint.Endo p (flat I) :=
  GpFruit.Cut.mask p fun i => G.height i ≤ n

lemma mask_norm (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖G.mask p n‖ ≤ 1 := norm_extend _

lemma idem (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (G.mask p n).comp (G.mask p n) = G.mask p n :=
  ContinuousLinearMap.ext fun x => (GpFruit.Cut.masked (fun i => G.height i ≤ n) x).fixed

lemma bounded {A : Map p I J} (ha : Lower G.height V.height A) (n : ℕ) :
    (V.mask p n).comp ((Tate.extend A).comp (G.mask p n)) =
      (Tate.extend A).comp (G.mask p n) := by
  apply GammaProg.RH.Toric.eq_points
  intro i
  change V.mask p n (Tate.extend A (G.mask p n (basis p i))) = Tate.extend A (G.mask p n (basis p i))
  simp only [mask,GpFruit.Cut.mask_basis]
  split
  · rename_i he
    apply GpFruit.Cut.Live.fixed
    intro j hj
    rw [extend_matrix,ha i j (by omega)]
    rfl
  rw [map_zero,map_zero]

lemma finite (p : ℕ) [Fact p.Prime] (n : ℕ) :
    FiniteDimensional ℂ_[p] (G.mask p n).toLinearMap.range := by
  let C := (G.cut n).low
  let U := (G.mask p n).toLinearMap.range
  let r : U →ₗ[ℂ_[p]] (C → ℂ_[p]) :=
    ⟨⟨fun x i => x.val i.val,fun _ _ => rfl⟩, fun _ _ => rfl⟩
  apply FiniteDimensional.of_injective r
  rintro ⟨x,a,rfl⟩ ⟨y,b,rfl⟩ he
  apply Subtype.ext
  apply WeightedC0.ext
  intro i
  by_cases hi : G.height i ≤ n
  · have hm : i ∈ C := ((G.cut n).mem i).mpr (by rw [G.value];exact hi)
    exact congrFun he ⟨i,hm⟩
  · change G.mask p n a i = G.mask p n b i
    rw [mask,GpFruit.Cut.mask_val,GpFruit.Cut.mask_val,ite_eq_right hi,ite_eq_right hi]

lemma finite_comp (A : Arrow p (flat I) (flat J)) (n : ℕ) :
    FiniteDimensional ℂ_[p] (A.comp (G.mask p n)).toLinearMap.range := by
  have := G.finite p n
  change FiniteDimensional ℂ_[p] (A.toLinearMap.comp (G.mask p n).toLinearMap).range
  rw [LinearMap.range_comp]
  infer_instance

lemma reaches (s : Finset I) : ∀ᶠ n : ℕ in Filter.atTop, ∀ i ∈ s, G.height i ≤ n :=
  Filter.eventually_atTop.2 ⟨s.sup G.height,fun _ hn i hi => (le_sup hi).trans hn⟩

lemma eventually_close (A : Arrow p (flat J) (flat I)) (ha : IsNuclear A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ‖A - (G.mask p n).comp A‖ ≤ ε := by
  have hf := (ha.eventually (gt_mem_nhds hε))
  let s := (Filter.eventually_cofinite.mp hf).toFinset
  filter_upwards [G.reaches s] with n hn
  have he : G.mask p n = truncProj (G.cut n).low := by
    apply ContinuousLinearMap.ext
    intro x
    apply WeightedC0.ext
    intro i
    rw [truncProj_apply,mask,GpFruit.Cut.mask_val,(G.cut n).mem,G.value]
  rw [he]
  apply norm_sub_truncProj_comp_le _ _ hε.le
  intro i hi
  by_contra hh
  exact hi (((G.cut n).mem i).mpr (by rw [G.value];apply hn i;simpa [s] using not_lt.mpr (le_of_not_ge hh)))

end Floor
namespace Contraction
variable {D : Map p I J} {E : Map p J K}
  (s : Contraction g v u D E)

include s in
lemma lifted (y : Ball p J) :
    Tate.extend D (Tate.extend s.up y) + Tate.extend s.down (Tate.extend E y) = y := by
  have he : D.comp s.up + s.down.comp E = LinearMap.id := LinearMap.ext s.hom
  have h := congrArg Tate.extend he
  rw [extend_add,extend_comp,extend_comp,extend_id] at h
  exact DFunLike.congr_fun h y

lemma analytic {C : Arrow p (flat I) (flat J)} {A : Arrow p (flat J) (flat K)}
    (hn : ‖C‖ ≤ 1) (hm : ‖A‖ ≤ 1) (hz : E.comp D = 0)
    (h₁ : ∀ z, Tate.extend E (C z) + A (Tate.extend D z) = 0)
    (h₂ : ∀ z, A (C z) = 0) :
    Contract (Tate.extend D) C (Tate.extend E) A (Tate.extend s.up) (Tate.extend s.down) := by
  refine ⟨norm_extend _,hn,norm_extend _,hm,norm_extend _,norm_extend _,s.lifted,?_,h₁,h₂⟩
  intro z
  rw [← ContinuousLinearMap.comp_apply,← extend_comp,hz,extend_zero]
  rfl

end Contraction
end GammaProg.Stairs
end
end

/- WholeCut -/
section
-- Adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

open GammaDwork Finset Equiv GpFruit.Rank
open GpFruit.Rank.Tate (Ball Lattice Lower Travel basis)
open GpFruit.Thin.Ordered.Slices (Cut)
open GpFruit.Fiber.Koszul (parity)
open GammaProg.Stairs
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube
open Flat
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {t n m k : ℕ}

namespace Body

def room (J : Type) [Fintype J] [LinearOrder J] (w : Heights X) (t : ℕ) :
    Floor (Whole J X t) where
  height := fun z => w.h t z.2
  cut H :=
    { height := fun z => w.h t z.2
      low := marks (Face J t) (w.finite t H).toFinset
      mem z := by simp only [marks,mem_product,mem_univ,true_and,Set.Finite.mem_toFinset]; rfl }
  value _ _ := rfl

lemma finite (J : Type) [Fintype J] [LinearOrder J] (w : Heights X) (t h : ℕ) :
    {z : Whole J X t | (room J w t).height z ≤ h}.Finite :=
  (Set.finite_univ.prod (w.finite t h)).subset fun _ hz => ⟨Set.mem_univ _,hz⟩

lemma at_face (I L : Face J t) (a : X t) :
    get L (basis p (I,a)) = if L = I then basis p a else 0 := by
  rw [← Flat.basis_pair]
  split
  · subst L;rw [get_put]
  · exact get_other ‹_› _

variable {w : Heights X} {C : Data p J X} (s : Integral C w)
include s in
theorem bounded (t : ℕ) :
    Bounded (room J w (t+1)).height (room J w t).height (C.lower t) := by
  constructor
  · rintro ⟨u,a⟩ ⟨v,b⟩
    rw [← get_apply v,C.lower_apply,WeightedC0.sum_apply]
    apply sum_unit
    intro i
    by_cases hi : i ∈ v.val
    · rw [C.edge_in _ _ hi,WeightedC0.zero_apply,norm_zero]
      exact zero_le_one
    rw [C.edge_out _ _ hi,at_face,WeightedC0.smul_apply,norm_mul,parity_unit,one_mul]
    split
    · exact (s.edge t i).norm a b
    · rw [map_zero,WeightedC0.zero_apply,norm_zero]
      exact zero_le_one
  · rintro ⟨u,a⟩ ⟨v,b⟩ hab
    rw [← get_apply v,C.lower_apply,WeightedC0.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ v.val
    · rw [C.edge_in _ _ hi,WeightedC0.zero_apply]
    rw [C.edge_out _ _ hi,at_face,WeightedC0.smul_apply]
    split
    · rw [(s.edge t i).lower a b hab,mul_zero]
    · rw [map_zero,WeightedC0.zero_apply,mul_zero]

def integral (t : ℕ) : Map p (Whole J X (t+1)) (Whole J X t) :=
  Bounded.integral (finite J w t) (bounded s t)

lemma lower (t : ℕ) :
    Lower (room J w (t+1)).height (room J w t).height (integral s t) :=
  Bounded.integral_lower _ _

lemma recover (t : ℕ) : Tate.extend (integral s t) = C.lower t := Bounded.recover _ _

lemma square (t : ℕ) : (integral s t).comp (integral s (t+1)) = 0 := by
  apply extend_faithful
  rw [Tate.extend_comp,recover,recover]
  exact ContinuousLinearMap.ext (C.lower_square t)

lemma entry (t : ℕ) (a b) :
    (integral s t (Finsupp.single a 1) b : ℂ_[p]) = C.lower t (basis p a) b :=
  Bounded.entry _ _ a b
end Body
end GpFruit.Nuclear.Cube
end
end

/- Unmark -/
section
-- Adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

open GammaDwork Finset GpFruit.Rank.Tate GpFruit.Thin.Ordered
open GpFruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube.Body
open GpFruit.Nuclear.Cube.Bridge (Letters heights measure arrow Agree parity_map val_sum relations mem_relations)
open Flat GpFruit.Thin.Ordered.Slices
variable {A B J K : Type} [Fintype A] [Fintype B] [Field K]
    {p : ℕ} [Fact p.Prime] {t k H h : ℕ}
    [Fintype J] [LinearOrder J] {C : Data p J (Letters B A)}
    (A₀ : Integral C (heights B A)) (φ : padicValSubring p →+* K)

abbrev Stratum (B A J : Type) [Fintype A] [Fintype B] [Fintype J] [LinearOrder J]
    (t H h : ℕ) :=
  ↥(level ((room J (heights B A) t).cut H).weight h)

abbrev Layer (B A J K : Type) [Fintype A] [Fintype B] [Fintype J] [LinearOrder J]
    (t H h : ℕ) := Stratum B A J t H h → K

lemma atom_height (a : Stratum B A J t H h) :
    measure B A t a.val.val.2 = h := (mem_filter.mp a.property).2

def point (u : Face J t) (x : Letters B A t) (hx : measure B A t x = h)
    (hh : h ≤ H) : Stratum B A J t H h :=
  ⟨⟨(u,x),(((room J (heights B A) t).cut H).mem _).mpr (hx.le.trans hh)⟩,
    mem_filter.mpr ⟨mem_univ _,hx⟩⟩

lemma point_eta (a : Stratum B A J t H h) (hh : h ≤ H) :
    point a.val.val.1 a.val.val.2 (atom_height a) hh = a := rfl

def pick (u : Face J t) (v : Layer B A J K t H h) :
    Model.Dict (Sigil.shelves B) A K t :=
  ∑ a : Stratum B A J t H h,
    v a • if u = a.val.val.1 then unitVec K a.val.val.2 else 0

lemma pick_apply (u : Face J t) (v : Layer B A J K t H h)
    (x : Letters B A t) (hx : measure B A t x = h) (hh : h ≤ H) :
    pick u v x = v (point u x hx hh) := by
  rw [pick,Finsupp.finsetSum_apply,sum_eq_single_of_mem (point u x hx hh) (mem_univ _)]
  · simp [point,unitVec]
  intro a _ ha
  split
  · rename_i hu
    have hne : a.val.val.2 ≠ x := fun he => ha (Subtype.ext (Subtype.ext (Prod.ext hu.symm he)))
    rw [Finsupp.smul_apply,unitVec,Finsupp.single_eq_of_ne hne.symm,smul_zero]
  rw [smul_zero,Finsupp.zero_apply]

lemma pick_pure (u : Face J t) (v : Layer B A J K t H h) :
    Model.Pure (Model.weight (Sigil.shelves B) t) h (pick u v) := by
  intro x hx
  by_contra hn
  apply hx
  rw [pick,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro a _
  split
  · have hne : x ≠ a.val.val.2 := fun he => hn (he.symm ▸ atom_height a)
    rw [Finsupp.smul_apply,unitVec,Finsupp.single_eq_of_ne hne,smul_zero]
  rw [smul_zero,Finsupp.zero_apply]

lemma pick_single (u : Face J t) (z : Stratum B A J t H h) :
    pick u (Pi.single z (1 : K)) =
      if u = z.val.val.1 then unitVec K z.val.val.2 else 0 := by
  rw [pick,sum_eq_single_of_mem z (mem_univ _),Pi.single_eq_same,one_smul]
  exact fun a _ ha => by rw [Pi.single_eq_of_ne ha,zero_smul]

def face (M : Finset J) (hm : M.card = k) : Face J (0+k) := ⟨M,by omega⟩

def decode (v : Layer B A J K (0+k) H h) : Model.Chain (Sigil.shelves B) A J K 0 k :=
  fun M => if hm : M.card = k then pick (face M hm) v else 0

lemma decode_cell (v : Layer B A J K (0+k) H h)
    (M : Finset J) (hm : M.card = k) :
    decode v M = pick (face M hm) v := by rw [decode,dite_eq_left hm]

lemma decode_level (v : Layer B A J K (0+k) H h) :
    Model.Level (Sigil.shelves B) 0 h k (decode v) := by
  constructor
  · exact fun M he => by rw [decode,dite_eq_right he]
  intro M x hx
  by_cases hm : M.card = k
  · rw [decode_cell v M hm] at hx
    exact pick_pure _ v x hx
  rw [decode,dite_eq_right hm,Finsupp.zero_apply] at hx
  exact (hx rfl).elim

def encode (y : Model.Chain (Sigil.shelves B) A J K 0 k) (H h : ℕ) : Layer B A J K (0+k) H h :=
  fun a => y a.val.val.1.val a.val.val.2

lemma encode_decode (v : Layer B A J K (0+k) H h) (hh : h ≤ H) :
    encode (decode v) H h = v := by
  funext a
  have he := a.val.val.1.property
  rw [encode,decode_cell v _ (show a.val.val.1.val.card = k by omega)]
  exact pick_apply a.val.val.1 v _ (atom_height a) hh

lemma decode_encode (y : Model.Chain (Sigil.shelves B) A J K 0 k) (hh : h ≤ H)
    (hy : Model.Level (Sigil.shelves B) 0 h k y) :
    decode (encode y H h) = y := by
  funext M
  by_cases hm : M.card = k
  · ext x
    by_cases hx : measure B A (0+k) x = h
    · rw [decode_cell _ _ hm,pick_apply _ _ x hx hh];rfl
    have h₁ := (decode_level (encode y H h)).2 M x
    have h₂ := hy.2 M x
    exact (not_ne_iff.mp (mt h₁ hx)).trans (not_ne_iff.mp (mt h₂ hx)).symm
  rw [decode,dite_eq_right hm,hy.1 M hm]

def read (B A J K : Type) [Fintype A] [Fintype B] [Fintype J] [LinearOrder J] [Field K]
    (k H h : ℕ) : Layer B A J K (0+k) H h →ₗ[K] Model.Chain (Sigil.shelves B) A J K 0 k := by
  refine ⟨⟨fun v => decode v,?_⟩,?_⟩
  · intro x y
    funext M
    simp only [Pi.add_apply,decode,pick]
    split
    · simp only [add_smul,sum_add_distrib]
    · rw [add_zero]
  intro a x
  funext M
  simp only [Pi.smul_apply,decode,pick,RingHom.id_apply]
  split
  · simp only [smul_eq_mul,← smul_smul,← Finset.smul_sum]
  · rw [smul_zero]

def symbol (t H h : ℕ) :
    Layer B A J K (t+1) H h →ₗ[K] Layer B A J K t H h :=
  let U := (room J (heights B A) (t+1)).cut H
  let V := (room J (heights B A) t).cut H
  (block U.weight V.weight ((U.matrix V (integral A₀ t)).map φ) h).mulVecLin

lemma symbol_single (z : Stratum B A J (t+1) H h)
    (u : Stratum B A J t H h) :
    symbol A₀ φ t H h (Pi.single z 1) u =
      φ (integral A₀ t (unitVec (padicValSubring p) z.val.val) u.val.val) := by
  simp only [symbol,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rfl

variable (M : Finset J) (hm : M.card = k)
    (u : Face J (0+k+1))

lemma on_edge (i : J) (hi : i ∉ M) (a : Letters B A (0+k+1))
    (x : Letters B A (0+k)) :
    C.edge (face M hm) i (basis p (u,a)) x =
      (padicValSubring p).subtype (parity (padicValSubring p) i M *
        if insert i M = u.val then arrow A₀ (0+k) i (unitVec _ a) x else 0) := by
  rw [C.edge_out _ _ (show i ∉ (face M hm).val from hi),at_face,WeightedC0.smul_apply]
  have he : above (face M hm) i hi = u ↔ insert i M = u.val := Subtype.ext_iff
  rw [map_mul (padicValSubring p).subtype,parity_map]
  simp only [he]
  split
  · exact congrArg (parity ℂ_[p] i M * ·)
      (Bounded.entry ((heights B A).finite _) (A₀.edge _ i) a x).symm
  rw [map_zero,WeightedC0.zero_apply,map_zero]
  rfl

lemma matrix_cell (a : Letters B A (0+k+1))
    (x : Letters B A (0+k)) :
    integral A₀ (0+k) (unitVec _ (u,a)) (face M hm,x) =
      ∑ i ∈ univ \ M, parity (padicValSubring p) i M *
        if insert i M = u.val then arrow A₀ (0+k) i (unitVec _ a) x else 0 := by
  apply Subtype.ext
  rw [unitVec,entry,← get_apply,C.lower_apply,WeightedC0.sum_apply]
  rw [← sum_subset (subset_univ (univ \ M)) (by
    intro i h hl
    have hi : i ∈ M := by simpa [h] using hl
    rw [C.edge_in _ _ (show i ∈ (face M hm).val from hi),WeightedC0.zero_apply])]
  rw [val_sum]
  apply sum_congr rfl
  exact fun i hi => on_edge A₀ M hm u i (mem_sdiff.mp hi).2 a x

set_option maxHeartbeats 800000 in
lemma pick_symbol (z : Stratum B A J (0+k+1) H h) (hh : h ≤ H) :
    pick (face M hm) (symbol A₀ φ (0+k) H h (Pi.single z 1)) =
      ∑ i ∈ univ \ M, parity K i M •
        if insert i M = z.val.val.1.val then
          Sigil.portion φ (measure B A (0+k)) h
            (arrow A₀ (0+k) i (unitVec _ z.val.val.2))
        else 0 := by
  ext x
  rw [Finsupp.finsetSum_apply]
  by_cases hx : measure B A (0+k) x = h
  · rw [pick_apply _ _ _ hx hh,symbol_single]
    change φ (integral A₀ (0+k) (unitVec _ (z.val.val.1,z.val.val.2))
      (face M hm,x)) = _
    rw [matrix_cell,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,parity_map,Finsupp.smul_apply,smul_eq_mul]
    split
    · rw [Sigil.portion_apply,ite_eq_left hx]
    · rw [map_zero,Finsupp.zero_apply]
  have hz := pick_pure (face M hm) (symbol A₀ φ (0+k) H h
    (Pi.single z 1)) x
  rw [not_ne_iff.mp (mt hz hx)]
  symm
  apply sum_eq_zero
  intro i _
  rw [Finsupp.smul_apply]
  split
  · rw [Sigil.portion_apply,ite_eq_right hx,smul_zero]
  · rw [Finsupp.zero_apply,smul_zero]


variable {A₀ φ} {D : Model.Arrows (Sigil.shelves B) K J} {β : J → K}

lemma picked_unit (z : Stratum B A J (0+k+1) H h) (M : Finset J)
    (hm : M.card = k+1) :
    decode (k:=k+1) (Pi.single z (1:K)) M =
      if M = z.val.val.1.val then unitVec K z.val.val.2 else 0 := by
  rw [decode_cell _ M hm]
  have he : face M hm = z.val.val.1 ↔ M = z.val.val.1.val := Subtype.ext_iff
  have hh := pick_single (K:=K) (face M hm) z
  simp only [he] at hh
  refine Eq.trans (congrArg (pick (face M hm)) ?_) hh
  congr 1
  all_goals exact Subsingleton.elim _ _

set_option maxHeartbeats 700000 in
lemma compare_single (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H)
    (z : Stratum B A J (0+k+1) H h) (M : Finset J) :
    decode (symbol A₀ φ (0+k) H h (Pi.single z 1)) M -
      Model.boundary (Sigil.shelves B) D β 0 k (decode (k := k+1) (Pi.single z 1)) M ∈
      Bridge.relations B A K (0+k) := by
  rw [Model.boundary_apply]
  by_cases hm : M.card = k
  · rw [decode_cell _ _ hm,pick_symbol _ _ _ _ _ hh,← sum_sub_distrib]
    apply Submodule.sum_mem
    intro i hi
    have hi' := (mem_sdiff.mp hi).2
    have hmi : (insert i M).card = k+1 := by rw [card_insert_of_notMem hi',hm]
    rw [picked_unit z _ hmi]
    by_cases e : insert i M = z.val.val.1.val
    · rw [ite_eq_left e,ite_eq_left e,← smul_sub]
      apply Submodule.smul_mem
      have hcard := card_le_univ z.val.val.1.val
      rw [z.val.val.1.property,hc] at hcard
      have hx := ha _ (Nat.le_of_succ_le_succ hcard) i z.val.val.2
        ((atom_height z).le.trans hh)
      rw [atom_height z] at hx
      exact (Bridge.mem_relations _).mpr hx
    · rw [ite_eq_right e,ite_eq_right e]
      simp only [smul_zero,map_zero,sub_zero]
      exact Submodule.zero_mem _
  rw [(decode_level _).1 M hm,sum_eq_zero,sub_zero]
  · exact Submodule.zero_mem _
  intro i hi
  have hne : (insert i M).card ≠ k+1 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2]
    exact fun he => hm (Nat.succ.inj he)
  rw [(decode_level (k := k+1) (Pi.single z (1 : K))).1 _ hne,map_zero,smul_zero]

set_option maxHeartbeats 850000 in
lemma compare (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H)
    (v : Layer B A J K (0+k+1) H h) (M : Finset J) :
    Model.Vanishes (Sigil.shelves B) (0+k)
      (decode (symbol A₀ φ (0+k) H h v) M -
        Model.boundary (Sigil.shelves B) D β 0 k (decode (k := k+1) v) M) := by
  let Ψ := read B A J K k H h
  let Φ := read B A J K (k+1) H h
  let P := Model.boundary (A := A) (Sigil.shelves B) D β 0 k
  let G := Ψ.comp (symbol A₀ φ (0+k) H h) - P.comp Φ
  apply (Bridge.mem_relations _).mp
  change G v M ∈ _
  let e := Pi.basisFun K (Stratum B A J (0+k+1) H h)
  rw [← e.sum_repr v,map_sum,Finset.sum_apply]
  apply Submodule.sum_mem
  intro z _
  rw [map_smul,Pi.smul_apply]
  apply Submodule.smul_mem
  rw [show e z = Pi.single z 1 from Pi.basisFun_apply _ _ _]
  exact compare_single hc ha hh z M

lemma exact_layer (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H)
    (he : GammaProg.Full.ExactAll (Sigil.shelves B) D β A h) (k : ℕ) :
    (symbol A₀ φ (0+k) H h).ker ≤ (symbol A₀ φ (0+k+1) H h).range := by
  intro v hv
  change symbol A₀ φ (0+k) H h v = 0 at hv
  by_cases hk : k < Fintype.card J
  · have hz : Model.Cycle (Sigil.shelves B) D β 0 k (decode (k:=k+1) v) := by
      intro M
      have hm := (Bridge.mem_relations _).mpr (compare (k:=k) hc ha hh v M)
      have ht : decode (B:=B) (A:=A) (K:=K) (J:=J) (k:=k) (H:=H) (h:=h) 0 =
          0 := (read B A J K k H h).map_zero
      rw [hv,ht,Pi.zero_apply,zero_sub,neg_mem_iff] at hm
      exact (Bridge.mem_relations _).mp hm
    obtain ⟨y,hy,hl⟩ := he k hk _ (decode_level _ ) hz
    let r := symbol A₀ φ (0+k+1) H h (encode (k:=k+2) y H h)
    refine ⟨encode (k:=k+2) y H h,?_⟩
    have ht : decode (k:=k+1) r = decode (k:=k+1) v := by
      funext M
      have hm := compare (k:=k+1) hc ha hh (encode (k:=k+2) y H h) M
      rw [decode_encode y hh hy,hl] at hm
      exact sub_eq_zero.mp hm
    exact (encode_decode (k:=k+1) r hh).symm.trans (by rw [ht,encode_decode (k:=k+1) v hh])
  · refine ⟨0,?_⟩
    funext a
    have hg := card_le_univ a.val.val.1.val
    rw [a.val.val.1.property] at hg
    omega

theorem compatible {D' : Model.Arrows (Sigil.shelves B) (PadicResidueField p) J}
    {β' : J → PadicResidueField p} (hc : Fintype.card J = Fintype.card B + 1)
    (ha : ∀ H, Agree A₀ (padicRed p) D' β' H)
    (he : ∀ h, GammaProg.Full.ExactAll (Sigil.shelves B) D' β' A h) (k : ℕ) :
    Nonempty (GammaProg.Stairs.Contraction
      (room J (heights B A) (k+2)).height (room J (heights B A) (k+1)).height
        (room J (heights B A) k).height (integral A₀ (k+1)) (integral A₀ k)) := by
  refine GammaProg.Stairs.Floor.global (G:=room J (heights B A) (k+2))
    (V:=room J (heights B A) (k+1)) (U:=room J (heights B A) k)
    (lower _ _) (lower _ _) (square _ _) ?_
  intro n h hh
  have ht := exact_layer hc (ha n) hh (he h) k
  rw [zero_add] at ht
  exact ht
end GpFruit.Nuclear.Cube.Body
end
end

/- Origin -/
section
-- Adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage

open Silent.Tate (Noninc cross_noninc cross_lift)
open Nuclear.Cube (Bounded Data Integral)
open Nuclear.Cube.Bridge (Letters heights measure)
open Rank.Tate (Lattice unitVec includeFinite)
open Thin.Ordered

variable {p t : ℕ} [Fact p.Prime] {A B K : Type} [Field K]
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)
variable (φ : padicValSubring p →+* K)

theorem preliminary_all (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (preliminary A hb S ht i (unitVec _ x)) =
      Model.edge (Sigil.shelves B) (stencil hb S φ) (fun i => φ (Pivot.tc (S.β i))) A t i (unitVec K x) := by
  rw [Model.edge,LinearMap.sub_apply,LinearMap.smul_apply]
  change _ = Model.lift _ _ _ (inked hb S φ t (some i)) _ -
    φ (Pivot.tc (S.β i)) • Model.lift _ _ _ (inked hb S φ t none) _
  rw [← plainEntry_top A hb S φ ht,← plainEntry_top A hb S φ ht]
  apply Finsupp.ext
  intro y
  simp only [Sigil.portion_apply,preliminary,LinearMap.sub_apply,LinearMap.smul_apply,
    Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,map_sub,map_mul]
  by_cases hj : measure B A t y = measure B A (t+1) x <;> simp [hj]


theorem finalEntry_all (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    Model.Vanishes (Sigil.shelves B) t
      (Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (finalEntry A hb S t i (unitVec _ x)) -
       Model.edge (Sigil.shelves B) (stencil hb S φ) (fun i => φ (Pivot.tc (S.β i))) A t i (unitVec K x)) := by
  rw [← preliminary_all A hb S φ ht i x]
  cases t with
  | zero =>
    exact Silent.Tate.portion_vanish φ _ _ (finalEntry_trim A hb S ht i x) _
  | succ t =>
    have he : finalEntry A hb S (t+1) i (unitVec _ x) =
        preliminary A hb S ht i (unitVec _ x) := by
      apply Finsupp.ext
      intro y
      apply Subtype.ext
      have eq := DFunLike.congr_fun (finalEntry_trim A hb S ht i x) y
      rw [← Rank.Tate.include_apply,← Rank.Tate.include_apply]
      exact eq
    rw [he,sub_self]
    rfl

variable [LinearOrder (Option B)] {A}


theorem agree_all {C : Data p (Option B) (Letters B A)} (hc : C.D = modelDiff A hb S)
    (ok : Integral C (heights B A)) (H : ℕ) :
    Nuclear.Cube.Bridge.Agree ok φ (stencil hb S φ) (fun i => φ (Pivot.tc (S.β i))) H := by
  intro t ht i x _
  have he : C.D t i = Rank.Tate.extend (finalEntry A hb S t i) := by
    rw [hc]
    exact (Bounded.recover _ _).symm
  rw [Nuclear.Cube.Bridge.arrow_eq ok t i he]
  exact finalEntry_all A hb S φ (Nat.succ_le_succ ht) i x

open Nuclear.Cube GammaProg.Stairs
variable {d l : ℕ} (e : A ≃ Fin d ⊕ Fin l)

def shrink (S : Stage p B) (a : Bar p) : Stage p B := { S with β := fun i => a*S.β i }

lemma shrink_scalar (i : Option B) (a : Bar p) :
    (S.shrink a).scalar i = teichLift p a * S.scalar i := teichLift_mul _ _

lemma shrink_one : S.shrink 1 = S := by simp [shrink]

lemma shrink_zero (i : Option B) : (S.shrink 0).scalar i = 0 := by
  rw [shrink_scalar,teichLift_zero,zero_mul]

def originData (S : Stage p B) := modelStill e hb (S.shrink 0)

def initial (A B : Type) [Fintype A] [Fintype B] [LinearOrder (Option B)] (t : ℕ) := Body.room (Option B) (heights B A) t

abbrev core (S : Stage p B) (t : ℕ) :=
  Body.integral (edgeIntegral hb (S.shrink 0) (C:=originData hb e S) rfl) t

theorem contraction (t : ℕ) :
    Nonempty (Contraction (initial A B (t+2)).height (initial A B (t+1)).height
      (initial A B t).height (core hb e S (t+1)) (core hb e S t)) := by
  let T := S.shrink 0
  let ok : Integral (originData hb e S) (heights B A) := edgeIntegral hb T rfl
  have hg := agree_all hb T (padicRed p) (C:=originData hb e S) rfl ok
  have hu : (fun i => padicRed p (Pivot.tc (T.β i))) = 0 := by
    funext i
    have ht : Pivot.tc (T.β i) = 0 := Subtype.ext (S.shrink_zero i)
    rw [ht,map_zero,Pi.zero_apply]
  rw [hu] at hg
  exact Body.compatible Fintype.card_option hg
    (GammaProg.Full.exact_all A (Fiber.Symbol.alpha_nodes (padicRed p) T)
      (Or.inr rfl) Fintype.card_option hb (GammaProg.Full.shelves_valid B)
      (stencil_correct hb T (padicRed p))) t

end GpFruit.Stage
end
end
