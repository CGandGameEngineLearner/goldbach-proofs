import BlockRead
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
open Module
noncomputable section
open scoped Classical
variable {A V : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] {G J : Subgroup Aˣ}
  {n : ℕ} (H : Subgroup (Fin n → G)) [AddCommGroup V] [Module ℂ V] (ρ : H →* End ℂ V)

omit [Module.Finite ℂ A] in
theorem constant_slot (a : G) : RegularSlot (fun _ : Fin n → G => a) :=
  ⟨fun l => (regularTuples G n).algebraMap_mem (l a.val.val),
   fun l => (regularTuples G n).algebraMap_mem (l (a.val⁻¹).val)⟩

theorem regular_block (q r : (Fin n → G) ⧸ H) {f : (Fin n → G) → ℂ}
    (hf : f ∈ regularTuples G n) : (f ∘ blockArg H q r) ∈ regularTuples G n := by
  obtain ⟨p,rfl⟩ := hf
  apply regular_substitute
  intro j
  exact (constant_slot ((representative H q j)⁻¹)).mul
    ((RegularSlot.coord j).mul (constant_slot (representative H r j)))

def LocalRegular : Prop :=
  ∀ v (l : Dual ℂ V), ∃ p : TuplePolynomial A n, ∀ a : H, l (ρ a v) = tupleFunction G p a.val

variable (hind : (fun g => if g ∈ H then (1 : ℂ) else 0) ∈ regularTuples G n)
  (hr : LocalRegular H ρ)
include hind hr

theorem regular_read (q r : (Fin n → G) ⧸ H) (v : V) (l : Dual ℂ V) :
    (fun g => l (outerAction H ρ g (blockIn H r v) q)) ∈ regularTuples G n := by
  obtain ⟨p,hp⟩ := hr v l
  have e := (regularTuples G n).mul_mem (regular_block H q r hind)
    (regular_block H q r (show tupleFunction G p ∈ regularTuples G n from ⟨p,rfl⟩))
  exact (funext fun g => block_read H ρ q r g v l (tupleFunction G p) (fun a => (hp a).symm)).symm ▸ e

theorem outer_regular [Finite ((Fin n → G) ⧸ H)]
    (v : (Fin n → G) ⧸ H → V) (l : Dual ℂ ((Fin n → G) ⧸ H → V)) :
    (fun g => l (outerAction H ρ g v)) ∈ regularTuples G n := by
  let := Fintype.ofFinite ((Fin n → G) ⧸ H)
  have e : (fun g => l (outerAction H ρ g v)) =
      ∑ r, ∑ q, fun g => (l.comp (blockIn H q)) (outerAction H ρ g (blockIn H r (v r)) q) := by
    funext g
    conv => lhs; rw [block_decompose H v]
    simp only [map_sum,Finset.sum_apply,LinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro r _
    rw [← map_sum]
    exact congrArg l (block_decompose H _)
  rw [e]
  exact (regularTuples G n).sum_mem fun r _ =>
    (regularTuples G n).sum_mem fun q _ => regular_read H ρ hind hr q r _ _
