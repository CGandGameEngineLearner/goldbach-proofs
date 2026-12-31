import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.GL2Loci
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.LevelMaps

namespace LanglandsBCKit.LocalInterfaces

/-! The principal congruence subgroup at the standard vertex. The
inverse bound is a columnwise maximum argument over the valued field,
independent of residue characteristic. -/

noncomputable section
namespace LanglandsBCLocal.GL2

open ValuativeRel Coset
variable {F : Type*} [Field F] [ValuativeRel F] {g h : GroupOf F}

theorem entryOne (i j : Fin 2) :
    valuation F ((1 : Matrix (Fin 2) (Fin 2) F) i j) ≤ 1 := by
  rw [Matrix.one_apply]
  split <;> simp

theorem Principal.integral (hg : Principal g) (i j : Fin 2) :
    valuation F (g.val i j) ≤ 1 := by
  let I := (1 : Matrix (Fin 2) (Fin 2) F)
  have e := (valuation F).map_add ((g.val - I) i j) (I i j)
  rw [Matrix.sub_apply,sub_add_cancel] at e
  exact e.trans (max_le (hg i j).le (entryOne i j))

theorem Principal.contract (hg : Principal g) (b : Matrix (Fin 2) (Fin 2) F)
    (i j : Fin 2) {r : ValueGroupWithZero F} (hr : 0 < r)
    (hb : ∀ k, valuation F (b k j) ≤ r) :
    valuation F (((g.val - 1) * b) i j) < r := by
  rw [Matrix.mul_apply]
  apply (valuation F).map_sum_lt hr.ne'
  intro k _
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (hb k) zero_le).trans_lt (mul_lt_of_lt_one_left hr (hg i k))

theorem Principal.mul (hg : Principal g) (hh : Principal h) : Principal (g*h) := by
  intro i j
  rw [Units.val_mul, show g.val * h.val - 1 = (g.val - 1) * h.val + (h.val - 1) by
    rw [sub_mul, one_mul, ← add_sub_assoc, sub_add_cancel], Matrix.add_apply]
  exact ((valuation F).map_add _ _).trans_lt
    (max_lt (hg.contract _ _ _ one_pos (fun k => hh.integral k j)) (hh i j))

theorem Principal.inv (hg : Principal g) : Principal g⁻¹ := by
  intro i j
  let b := g⁻¹.val
  have he : (g.val - 1) * b = 1 - b := by rw [sub_mul,one_mul]; exact congrArg (· - b) g.val_inv
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_max_image (fun t => valuation F (b t j)) Finset.univ_nonempty
  have hmax (l : Fin 2) := hk l (Finset.mem_univ l)
  have hle : valuation F (b k j) ≤ 1 := by
    by_contra! ht
    have hx := hg.contract b k j (one_pos.trans ht) hmax
    rw [he, Matrix.sub_apply, Valuation.map_sub_swap] at hx
    have hy := (valuation F).map_add (b k j - (1 : Matrix (Fin 2) (Fin 2) F) k j)
      ((1 : Matrix (Fin 2) (Fin 2) F) k j)
    rw [sub_add_cancel] at hy
    exact (hy.trans_lt (max_lt hx ((entryOne k j).trans_lt ht))).false
  have hx := hg.contract b i j one_pos (fun l => (hmax l).trans hle)
  rw [he, Matrix.sub_apply, Valuation.map_sub_swap] at hx
  exact hx

variable (F) [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem principalOpen : IsOpen {g : GroupOf F | Principal g} := by
  have ho : IsOpen {x : F | valuation F x < 1} := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => IsValuativeTopology.mem_nhds_iff.mpr ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ((valuation F).map_add x y).trans_lt (max_lt hx hy)
  exact ho.matrix.preimage
    (show Continuous (fun g : GroupOf F => g.val - 1) from Units.continuous_val.sub continuous_const)

def principalSubgroup : OpenSubgroup (GroupOf F) where
  carrier := {g | Principal g}
  one_mem' := by intro i j; simp
  mul_mem' := Principal.mul
  inv_mem' := Principal.inv
  isOpen' := principalOpen F

theorem principalCompact : IsCompact (principalSubgroup F : Set (GroupOf F)) := by
  let B : Set (Matrix (Fin 2) (Fin 2) F) := Set.matrix {a : F | valuation F a ≤ 1}
  have hb : IsCompact B := (IsNonarchimedeanLocalField.isCompact_closedBall F 1).matrix
  have hc := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hb.prod (hb.image MulOpposite.continuous_op))
  refine hc.of_isClosed_subset (principalSubgroup F).isClosed ?_
  intro g hg
  exact ⟨Principal.integral hg, g⁻¹.val, (Principal.inv hg).integral, rfl⟩

def level : Level (GroupOf F) := ⟨principalSubgroup F, principalCompact F⟩

end LanglandsBCLocal.GL2
end

end LanglandsBCKit.LocalInterfaces
