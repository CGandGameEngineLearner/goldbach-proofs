import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourTrace
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Faces
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulsePaths
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SparseGraph

noncomputable section
namespace FTOD.Axis

open Finset
open scoped Classical

variable {r l j : ℕ}

/-- Lower corners of the exact cubic tiling. -/
def grid (r l : ℕ) : Finset (X l) :=
  univ.filter fun x => ∀ i, r+3 ∣ (x i).val

theorem mem_grid {x : X l} :
    x ∈ grid r l ↔ ∀ i, r+3 ∣ (x i).val := by
  rw [grid, mem_filter, and_iff_right (mem_univ x)]

theorem slide_box_mem {x y : X l} :
    y ∈ slide (boxSites r l) x ↔ ∃ u : X r, coord u + x = y := by
  constructor
  · intro h
    obtain ⟨z,hz,e⟩ := mem_map.mp h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact ⟨u,e⟩
  · rintro ⟨u,rfl⟩
    exact mem_map.mpr ⟨_,coord_mem l u,rfl⟩

theorem grid_cover (r l : ℕ) :
    (grid r l).biUnion (slide (boxSites r l)) = univ := by
  apply eq_univ_of_forall
  intro y
  let u : X r := fun i => (((y i).val % (r+3) : ℕ) : ZMod (r+3))
  let v : X l := fun i => (((r+3) * ((y i).val / (r+3)) : ℕ) : ZMod (l+3))
  have hv (i) : (v i).val = (r+3) * ((y i).val / (r+3)) := by
    refine ZMod.val_natCast_of_lt ?_
    have h := Nat.mod_add_div (y i).val (r+3)
    have hy := ZMod.val_lt (y i)
    omega
  refine mem_biUnion.mpr ⟨v, mem_grid.mpr (fun i => by rw [hv]; exact dvd_mul_right _ _),
    slide_box_mem.mpr ⟨u, ?_⟩⟩
  funext i
  have hu : (u i).val = (y i).val % (r+3) :=
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))
  change ((u i).val : ZMod (l+3)) + (((r+3) * ((y i).val / (r+3)) : ℕ) : ZMod (l+3)) = y i
  rw [hu,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

private theorem grid_spacing (h : r+3 ∣ l+3) {x : X l} (hx : x ∈ grid r l) (i : Fin 3) :
    (x i).val + (r+3) ≤ l+3 := by
  have hh : r+3 ∣ (l+3) - (x i).val := Nat.dvd_sub h (mem_grid.mp hx i)
  have ht := ZMod.val_lt (x i)
  have hu := Nat.le_of_dvd (by omega : 0 < (l+3) - (x i).val) hh
  omega

theorem grid_mod (h : r+3 ∣ l+3) {x : X l} (hx : x ∈ grid r l)
    (u : X r) (i : Fin 3) :
    (((coord u : X l) + x) i).val % (r+3) = (u i).val := by
  have hc := Nat.le_of_dvd (by omega : 0 < l+3) h
  have ht := ZMod.val_lt (u i)
  have he := grid_spacing h hx i
  have hw : ((coord u : X l) i).val = (u i).val := coord_val (by omega) u i
  rw [Pi.add_apply,ZMod.val_add_of_lt (by omega),hw]
  obtain ⟨a, ha⟩ := mem_grid.mp hx i
  rw [ha,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]

theorem grid_unique (h : r+3 ∣ l+3) {x y : X l} (hx : x ∈ grid r l) (hy : y ∈ grid r l)
    {u v : X r} (he : (coord u : X l) + x = coord v + y) : u = v ∧ x = y := by
  have huv : u = v := by
    funext i
    apply ZMod.val_injective
    rw [← grid_mod h hx u i,← grid_mod h hy v i,he]
  exact ⟨huv, add_left_cancel (huv ▸ he : (coord v : X l) + x = coord v + y)⟩

theorem grid_disjoint (h : r+3 ∣ l+3) :
    (↑(grid r l) : Set (X l)).PairwiseDisjoint (slide (boxSites r l)) := by
  intro x hx y hy hxy
  apply disjoint_left.mpr
  intro z hzx hzy
  obtain ⟨u,hu⟩ := slide_box_mem.mp hzx
  obtain ⟨v,hv⟩ := slide_box_mem.mp hzy
  exact hxy (grid_unique h hx hy (hu.trans hv.symm)).2

theorem grid_tiling (h : r+3 ∣ l+3) : Tiling (boxSites r l) (grid r l) :=
  ⟨grid_cover r l,grid_disjoint h⟩

theorem grid_tiling_eq (h : l+3 = (r+3)*(j+1)) : Tiling (boxSites r l) (grid r l) :=
  grid_tiling ⟨j+1,h⟩

theorem grid_card (h : l+3 = (r+3)*(j+1)) : (grid r l).card = (j+1)^3 := by
  have hh : r+3 ∣ l+3 := ⟨j+1,h⟩
  have hr := Nat.le_of_dvd (by omega : 0 < l+3) hh
  have hc := (grid_tiling hh).size
  rw [boxSites_card (by omega : r ≤ l)] at hc
  have hs : (grid r l).card * (r+3)^3 = (l+3)^3 := by exact_mod_cast hc
  rw [h,mul_pow,mul_comm] at hs
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hs

end FTOD.Axis

end

noncomputable section
namespace FTOD.Axis
open Finset Matrix
open scoped Classical

variable {l : ℕ} {B G : Finset (X l)}

/-- A swap outside a block fixes its entire Casimir observable. -/
theorem commute_away (B : Finset (X l)) {σ : Equiv.Perm (X l)}
    (h : ∀ x ∈ B, σ x = x) : Commute (spinK B) (FSM.T σ) := by
  have he : B.map σ.toEmbedding = B := by
    rw [map_eq_image]
    exact (image_congr (g:=fun x => x) (fun x hx => h x hx)).trans image_id'
  have hc := spinK_covariant σ B
  rw [he] at hc
  exact Commute.symm hc

theorem commute_disjoint {D : Finset (X l)} (h : Disjoint B D) :
    Commute (spinK B) (spinK D) := by
  rw [spinK_eq D]
  refine ((Commute.one_right _).smul_right _).add_right (Commute.smul_right ?_ _)
  refine Commute.sum_right _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => ?_
  split
  · exact Commute.zero_right _
  refine commute_away B fun x hx => ?_
  exact Equiv.swap_apply_of_ne_of_ne
    (fun e => disjoint_left.mp h hx (e.symm ▸ hi))
    (fun e => disjoint_left.mp h hx (e.symm ▸ hj))

/-- Ideal operator of a translated cell, with activation probability
still outside the operator and a single replica normalization. -/
def tileQ (B : Finset (X l)) (δ : ℝ) (x : X l) : SpinOp (X l) :=
  (-δ) • ((B.card:ℝ)⁻¹ • spinK (slide B x))

theorem tileQ_symm (B : Finset (X l)) (δ : ℝ) (x : X l) :
    (tileQ B δ x)ᵀ = tileQ B δ x := by
  rw [tileQ,transpose_smul,transpose_smul,spinK_transpose]

theorem Tiling.commute (h : Tiling B G) (δ : ℝ) (x y : G) :
    Commute (tileQ B δ x) (tileQ B δ y) := by
  by_cases he : x = y
  · subst y
    exact Commute.refl _
  have hd : Disjoint (slide B x) (slide B y) :=
    h.separate x.property y.property (fun e => he (Subtype.ext e))
  exact ((((commute_disjoint hd).smul_left _).smul_left _).smul_right _).smul_right _

theorem tileQ_sum (B G : Finset (X l)) (δ : ℝ) :
    (∑ x : G, tileQ B δ x) = (-δ) • quad B G := by
  rw [sum_coe_sort G (tileQ B δ),quad,Finset.smul_sum]
  rfl

theorem tileQ_replicas (B G : Finset (X l)) (δ p : ℝ) :
    p • (∑ x : G, tileQ B δ x) + p • (∑ x : G, tileQ B δ x) =
      (-(2*p*δ)) • quad B G := by
  rw [tileQ_sum, smul_smul, ← add_smul]
  congr 1
  ring

theorem Tiling.tileQ_mean (h : Tiling B G) (β t δ : ℝ) :
    mean l β t (∑ x : G, tileQ B δ x) / (V l:ℝ) = -δ * mean l β t (casimir B) := by
  rw [tileQ_sum,← h.representative]
  unfold mean
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc,mul_div_assoc]

private theorem unit_heat (l : ℕ) :
    FSM.T (1 : Equiv.Perm (X l)) = 1 := by
  ext u v
  simp [FSM.T,Matrix.one_apply,eq_comm]

theorem tileQ_read (r n : ℕ) (δ : ℝ) (x : X (r+n)) :
    FSM.T (Equiv.addRight x) *
      (δ • Pulse.read r n (Pulse.target r)) *
        FSM.T (Equiv.addRight x)⁻¹ = tileQ (boxSites r (r+n)) δ x := by
  let B := boxSites r (r+n)
  let u := Equiv.addRight x
  have he : FSM.T u * spinK B = spinK (slide B x) * FSM.T u :=
    spinK_covariant u B
  rw [Pulse.read_target, tileQ, boxSites_card (Nat.le_add_right r n),
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  change δ • ((-(1 / (V r:ℝ))) • (FSM.T u * spinK B * FSM.T u⁻¹)) = _
  rw [he,Matrix.mul_assoc,FSM.T_mul,mul_inv_cancel,unit_heat,mul_one,one_div,
    neg_smul,neg_smul,smul_neg]

open scoped Matrix.Norms.L2Operator

private theorem single_swap_norm (x y : X l) : ‖FSM.T (Equiv.swap x y)‖ ≤ 1 := by
  let T := FSM.T (Equiv.swap x y)
  have h : Tᴴ = T := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact FSM.T_transpose (Equiv.swap_mul_self _ _)
  have hs : T*T = 1 := by
    rw [show T = FSM.T (Equiv.swap x y) from rfl,FSM.T_mul,Equiv.swap_mul_self,unit_heat]
  have he := Matrix.l2_opNorm_conjTranspose_mul_self T
  rw [h,hs,norm_one] at he
  change ‖T‖ ≤ 1
  nlinarith only [he]

private theorem single_pair_norm (x y : X l) : ‖spinPair x y‖ ≤ 1 := by
  by_cases h : x = y
  · subst y
    rw [spinPair_self,norm_smul,norm_one,Real.norm_eq_abs]
    norm_num
  rw [spinPair_ne h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_one,Real.norm_eq_abs,Real.norm_eq_abs]
  norm_num
  linarith only [single_swap_norm x y]

theorem spinK_norm (B : Finset (X l)) :
    ‖spinK B‖ ≤ (B.card:ℝ)^2 := by
  rw [spinK_sum]
  calc
    _ ≤ ∑ _i ∈ B, ∑ _j ∈ B, (1:ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => single_pair_norm i j)
    _ = _ := by simp [pow_two]

theorem tileQ_norm (B : Finset (X l)) (x : X l) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖tileQ B δ x‖ ≤ δ * (B.card:ℝ) := by
  rw [tileQ,norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hδ,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (spinK_norm (slide B x)) (by positivity : (0:ℝ) ≤ (B.card:ℝ)⁻¹)).trans ?_) hδ
  rw [slide, card_map, pow_two, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) inv_mul_le_one

theorem tileQ_casimir (B : Finset (X l)) (δ : ℝ) (x : X l) :
    tileQ B δ x = (-δ) • ((B.card:ℝ) • casimir (slide B x)) := by
  rw [tileQ,casimir,show (slide B x).card = B.card from card_map _,
    smul_smul (B.card:ℝ)]
  by_cases h : (B.card:ℝ) = 0
  · simp [h]
  rw [show (B.card:ℝ) * ((B.card:ℝ)^2)⁻¹ = (B.card:ℝ)⁻¹ by field_simp]

end FTOD.Axis

end

noncomputable section
namespace FTOD.Axis

open Finset
open scoped Classical

variable {l : ℕ} {B D G : Finset (X l)}

/-- Vertices are actual grid centers. An edge records overlap of enlarged
supports, not just overlap of the original cells. -/
def tileGraph (D G : Finset (X l)) : Conflicts ↥G where
  nbr x := univ.filter fun y : G => x ≠ y ∧ ¬ Disjoint (slide D x) (slide D y)
  irrefl x := fun h => (mem_filter.mp h).2.1 rfl
  symm := by
    intro x y h
    obtain ⟨_,hne,hn⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,Ne.symm hne,fun hd => hn hd.symm⟩

theorem mem_tileGraph {x y : G} :
    y ∈ (tileGraph D G).nbr x ↔ x ≠ y ∧ ¬ Disjoint (slide D x) (slide D y) := by
  simp [tileGraph]

theorem tileGraph_degree (D G : Finset (X l)) : (tileGraph D G).Degree (D.card^2) := by
  intro x
  let N := (tileGraph D G).nbr x
  let f := fun p : X l × X l => (p.1 + x.val) - p.2
  have hsub : N.image Subtype.val ⊆ (D ×ˢ D).image f := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp (mem_tileGraph.mp hz).2
    obtain ⟨a,ha,e⟩ := mem_map.mp hu
    obtain ⟨b,hb,e'⟩ := mem_map.mp hu'
    have hh : a + x.val = b + z.val := e.trans e'.symm
    refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
    change a + x.val - b = z.val
    rw [hh,add_sub_cancel_left]
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ Subtype.val_injective, card_product, ← sq] at hc
  exact hc

theorem tileGraph_separate {x y : G} (hxy : x ≠ y) (h : y ∉ (tileGraph D G).nbr x) :
    Disjoint (slide D x) (slide D y) :=
  by_contra fun he => h (mem_tileGraph.mpr ⟨hxy,he⟩)

theorem tileGraph_independent {S : Finset ↥G} (h : (tileGraph D G).Independent S) :
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (slide D i) (slide D j) :=
  fun i hi j hj hne => tileGraph_separate hne ((tileGraph D G).independent_iff.mp h i hi j hj)

theorem slide_mono (h : B ⊆ D) (x : X l) : slide B x ⊆ slide D x := by
  intro z hz
  obtain ⟨u,hu,he⟩ := mem_map.mp hz
  exact mem_map.mpr ⟨u,h hu,he⟩

theorem tileGraph_cell {x y : G} (hB : B ⊆ D) (hxy : x ≠ y)
    (h : y ∉ (tileGraph D G).nbr x) :
    Disjoint (slide B x) (slide D y) :=
  (tileGraph_separate hxy h).mono_left (slide_mono hB x)

/-- Commutation with swaps outside a support is enough for the
Casimir side of the network separation condition. -/
theorem tileQ_separate {x y : G} (hB : B ⊆ D) (hxy : x ≠ y)
    (h : y ∉ (tileGraph D G).nbr x) (δ : ℝ) (M : SpinOp (X l))
    (ha : ∀ i ∉ slide D y, ∀ j ∉ slide D y, Commute (FSM.T (Equiv.swap i j)) M) :
    Commute (tileQ B δ x) M := by
  have hd := disjoint_left.mp (tileGraph_cell hB hxy h)
  unfold tileQ
  refine Commute.smul_left (Commute.smul_left ?_ _) _
  rw [spinK_eq]
  refine ((Commute.one_left _).smul_left _).add_left (Commute.smul_left ?_ _)
  refine Commute.sum_left _ _ _ fun i hi => Commute.sum_left _ _ _ fun j hj => ?_
  split
  · exact Commute.zero_left _
  exact ha i (hd hi) j (hd hj)

end FTOD.Axis

end
