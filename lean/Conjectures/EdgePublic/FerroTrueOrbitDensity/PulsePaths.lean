import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseGrowth
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Faces

noncomputable section
namespace FTOD.Pulse
open Matrix Finset Equiv
open scoped Classical Matrix.Norms.L2Operator

variable {r : ℕ}

/-- The same vertex of the small box in every ambient torus. -/
def place (x : X r) : Site r := fun _ => coord x

theorem place_ne {x y : X r} (h : x ≠ y) (l : ℕ) : place x l ≠ place y l :=
  fun e => h (coord_injective (Nat.le_add_right r l) e)

theorem place_next (x : X r) (i : Fin 3) (h : (x,i) ∉ upperEdges r) :
    up (place x) i = place (FSM.tip (x,i)) := by
  funext l
  exact tip_coord (r+l) x i h

private theorem box_path (P : X r → Prop)
    (h : ∀ (x : X r) (i : Fin 3), (x,i) ∉ upperEdges r → (P x ↔ P (FSM.tip (x,i))))
    (x : X r) : P x ↔ P 0 := by
  let d := fun y : X r => ∑ i, (y i).val
  suffices ∀ n : ℕ, ∀ y : X r, d y = n → (P y ↔ P 0) from this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    by_cases hz : y = 0
    · rw [hz]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    have hp : 0 < (y i).val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero (y i)).mp hi)
    have ht := ZMod.val_lt (y i)
    have ho : (1 : ZMod (r+3)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    have hv : (prev y i i).val = (y i).val - 1 := by
      simp only [prev,ite_true]
      rw [ZMod.val_sub (by omega),ho]
    have hd : d (prev y i) < n := by
      rw [← hy]
      refine sum_lt_sum ?_ ⟨i,mem_univ _,by rw [hv];omega⟩
      intro j _
      by_cases hji : j = i
      · rw [hji,hv];omega
      simp [prev,hji]
    have hn : (prev y i,i) ∉ upperEdges r := by
      intro e
      have he : (prev y i i).val = r+2 := (mem_filter.mp e).2
      omega
    have he := h (prev y i) i hn
    rw [(next_iff _ _ _).mpr (show prev y i = prev y i from rfl)] at he
    exact he.symm.trans (ih _ hd _ rfl)

theorem gen_reverse (x y : Site r) : gen (x,y) = gen (y,x) := by
  refine Subtype.ext ?_
  funext l
  exact congrArg FSM.T (Equiv.swap_comm (x l) (y l))

private theorem turn_place (x y z : X r) (hxy : x ≠ y) (hxz : x ≠ z) :
    turn (place y,place z) (place x,place y) = (place x,place z) := by
  refine Prod.ext ?_ ?_
  · funext l
    exact swap_apply_of_ne_of_ne (place_ne hxy l) (place_ne hxz l)
  · funext l
    exact swap_apply_left _ _

private theorem turn_back (x y z : X r) (hxy : x ≠ y) (hxz : x ≠ z) :
    turn (place y,place z) (place x,place z) = (place x,place y) := by
  refine Prod.ext ?_ ?_
  · funext l
    exact swap_apply_of_ne_of_ne (place_ne hxy l) (place_ne hxz l)
  · funext l
    exact swap_apply_right _ _

/-- Propagate a zero by adjoining an interior edge. The anchor may be
one endpoint of that edge, in which case the edge itself is already free. -/
theorem vanish_pairs (R : Pair r → Prop)
    (hz : ∀ z i, R (edge z i))
    (hp : ∀ z i q, R q → R (turn (edge z i) q))
    (hs : ∀ q, R q → R (q.2,q.1))
    (x y : X r) (hne : x ≠ y) :
    R (place x, place y) := by
  let P := fun u => x = u ∨ R (place x,place u)
  have hstep (u : X r) (i : Fin 3) (hu : (u,i) ∉ upperEdges r) :
      P u ↔ P (FSM.tip (u,i)) := by
    let v := FSM.tip (u,i)
    have he : edge (place u) i = (place u,place v) :=
      Prod.ext rfl (place_next u i hu)
    have hh := hz (place u) i
    rw [he] at hh
    change P u ↔ P v
    by_cases hxu : x = u
    · unfold P
      rw [hxu]
      exact iff_of_true (Or.inl rfl) (Or.inr hh)
    by_cases hxv : x = v
    · unfold P
      rw [hxv]
      exact iff_of_true (Or.inr (hs _ hh)) (Or.inl rfl)
    constructor
    · intro h
      have ht := hp (place u) i _ (h.resolve_left hxu)
      rw [he,turn_place x u v hxu hxv] at ht
      exact Or.inr ht
    · intro h
      have ht := hp (place u) i _ (h.resolve_left hxv)
      rw [he,turn_back x u v hxu hxv] at ht
      exact Or.inr ht
  have hh : P y := (box_path P hstep y).mpr ((box_path P hstep x).mp (Or.inl rfl))
  exact hh.resolve_left hne

def blockPairs (r : ℕ) : Box r :=
  ∑ x : X r, ∑ y : X r, if y = x then 0 else embed r (gen (place x,place y))

def unitPair (r : ℕ) : Box r := embed r (gen (place 0,place 0))

def target (r : ℕ) : Box r :=
  (-(1 / (V r : ℝ))) •
    (((V r : ℝ) - (V r : ℝ)^2 / 4) • unitPair r + (1/2:ℝ) • blockPairs r)

theorem read_unitPair (r l : ℕ) :
    read r l (unitPair r) = 1 := by
  rw [unitPair,read_embed]
  change FSM.T (swap (place (0:X r) l) (place (0:X r) l)) = 1
  rw [swap_self]
  ext u v
  simp [FSM.T,Matrix.one_apply,eq_comm]

theorem read_blockPairs (r l : ℕ) :
    read r l (blockPairs r) =
      ∑ i ∈ boxSites r (r+l), ∑ j ∈ boxSites r (r+l),
        if j = i then 0 else FSM.T (swap i j) := by
  have hi : Function.Injective (@coord r (r+l)) := coord_injective (Nat.le_add_right r l)
  rw [blockPairs,map_sum,boxSites,sum_image hi.injOn]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum,sum_image hi.injOn]
  refine sum_congr rfl fun y _ => ?_
  simp only [hi.eq_iff]
  by_cases h : y = x
  · rw [ite_eq_left h,ite_eq_left h,map_zero]
  rw [ite_eq_right h,ite_eq_right h]
  rfl

theorem read_target (r l : ℕ) :
    read r l (target r) = -(1 / (V r : ℝ)) • spinK (boxSites r (r+l)) := by
  rw [target,map_smul,map_add,map_smul,map_smul,read_unitPair,read_blockPairs,
    spinK_eq, boxSites_card (Nat.le_add_right r l)]

theorem vanish_block (f : Box r →L[ℝ] ℝ) (P : Pair r → Prop)
    (hz : ∀ z i, P (edge z i))
    (hp : ∀ z i q, P q → P (turn (edge z i) q))
    (hf : ∀ q, P q → f (embed r (gen q)) = 0)
    (hs : ∀ q, P q → P (q.2,q.1))
    (hn : ∀ q, 0 ≤ f (embed r (gen q))) :
    0 ≤ f (target r) := by
  have hsum : f (blockPairs r) = 0 := by
    rw [blockPairs,map_sum]
    refine sum_eq_zero fun x _ => ?_
    rw [map_sum]
    refine sum_eq_zero fun y _ => ?_
    by_cases h : y = x
    · rw [ite_eq_left h,map_zero]
    rw [ite_eq_right h]
    exact hf _ (vanish_pairs P hz hp hs x y (Ne.symm h))
  have hv : (4 : ℝ) ≤ (V r : ℝ) := by
    have hv' : 4 ≤ V r := le_trans (by decide : 4 ≤ 3^3)
      (Nat.pow_le_pow_left (Nat.le_add_left 3 r) 3)
    exact_mod_cast hv'
  have hneg : (V r:ℝ) - (V r:ℝ)^2 / 4 ≤ 0 := by nlinarith
  have hu : 0 ≤ f (unitPair r) := hn _
  rw [target,map_smul,map_add,map_smul,map_smul,hsum,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,mul_zero,add_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (by apply neg_nonpos.mpr;positivity)
    (mul_nonpos_of_nonpos_of_nonneg hneg hu)

end FTOD.Pulse
