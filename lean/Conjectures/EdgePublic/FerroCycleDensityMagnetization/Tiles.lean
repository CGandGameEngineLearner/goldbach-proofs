import Conjectures.EdgePublic.FerroCycleDensityMagnetization.WordPol

noncomputable section
namespace FTOD.CD
open Matrix hiding mul_inv_rev
open Filter Axis Equiv Finset NormedSpace Two
open scoped Topology Classical
variable {l r w : ℕ} {β : ℝ}

abbrev Letter (w : ℕ) := List (X w × X w)

def act (f : X w → X r) (p : Letter w) : Perm (X r) :=
  (p.map (fun z => swap (f z.1) (f z.2))).prod

lemma act_fix (f : X w → X r) (p : Letter w) (x : X r) (hx : x ∉ Set.range f) :
    act f p x = x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change (swap (f a.1) (f a.2) * act f p) x = x
    rw [Perm.mul_apply,ih]
    exact swap_apply_of_ne_of_ne (fun h => hx ⟨_,h.symm⟩) (fun h => hx ⟨_,h.symm⟩)

lemma act_shift {f g : X w → X r} (p : Letter w) (x : X r) (he : ∀ i, f i = g i + x) :
    SemiconjBy (FSM.T (Equiv.addRight x)) (FSM.T (act g p)) (FSM.T (act f p)) := by
  unfold SemiconjBy
  rw [FSM.T_mul,FSM.T_mul]
  congr 1
  induction p with
  | nil => simp [act]
  | cons a p ih =>
    change Equiv.addRight x * (swap (g a.1) (g a.2) * act g p) =
      (swap (f a.1) (f a.2) * act f p) * Equiv.addRight x
    rw [← mul_assoc,Equiv.mul_swap_eq_swap_mul,mul_assoc,ih,mul_assoc]
    simp [he]

lemma act_lift (h : r ≤ l) (f : X w → X r) (p : Letter w) :
    lift h (FSM.T (act f p)) = FSM.T (act (coord ∘ f) p) := by
  induction p with
  | nil => simp [act,unit_T]
  | cons a p ih =>
    change lift h (FSM.T (swap (f a.1) (f a.2) * act f p)) =
      FSM.T (swap (coord (f a.1)) (coord (f a.2)) * act (coord ∘ f) p)
    rw [← FSM.T_mul,← FSM.T_mul,map_mul,lift_swap,ih]

def point (j : ↥(grid w r)) (i : X w) : X r := coord i + j.val

def piece (p : Letter w) (j : ↥(grid w r)) := act (point j) p

theorem point_inj (hw : w+3 ∣ r+3) :
    Function.Injective (Function.uncurry (@point r w)) := by
  rintro ⟨j,i⟩ ⟨k,u⟩ h
  obtain ⟨h1,h2⟩ := grid_unique hw j.property k.property (u:=i) (v:=u) h
  exact Prod.ext (Subtype.ext h2) h1

lemma tile_add (hw : w+3 ∣ r+3) (j : ↥(grid w r)) (i : X w) :
    coord (point j i) = (coord i : X l) + coord j.val := by
  funext a
  have hh : w+3 ∣ (r+3) - (j.val a).val := Nat.dvd_sub hw (mem_grid.mp j.property a)
  have ht := ZMod.val_lt (j.val a)
  have he := Nat.le_of_dvd (by omega : 0 < (r+3) - (j.val a).val) hh
  have hu := ZMod.val_lt (i a)
  have hf := coord_val (by omega : w ≤ r) i a
  change (((((coord i : X r) a) + j.val a).val : ℕ) : ZMod (l+3)) = _
  rw [ZMod.val_add_of_lt (by omega),hf,Nat.cast_add]
  rfl

def obs (p : Letter w) (l : ℕ) (β : ℝ) := thermal l β (FSM.T (act (@coord w l) p))

theorem tile_obs (h : r ≤ l) (hw : w+3 ∣ r+3) (p : Letter w) (j : ↥(grid w r)) :
    thermal l β (lift h (FSM.T (piece p j))) = obs p l β := by
  rw [piece,act_lift,obs,thermal_mean,thermal_mean]
  exact mean_conj _ _ (coord j.val) (act_shift p _ (tile_add hw j))

lemma word_rev (f : X w → X r) (p : Letter w) : act f p.reverse = (act f p)⁻¹ := by
  induction p with
  | nil => simp [act]
  | cons a p ih =>
    rw [List.reverse_cons]
    simp only [act,List.map_append,List.prod_append,List.map_cons,List.prod_cons,
      List.map_nil,List.prod_nil,mul_one, mul_inv_rev,swap_inv] at ih ⊢
    rw [ih]

def tileSum (p : Letter w) (r : ℕ) := ∑ j : ↥(grid w r), sym (piece p j)

lemma tile_sym (p : Letter w) : (tileSum p r)ᵀ = tileSum p r := by
  simp [tileSum,sym,transpose_sum,transpose_add,add_comm]

lemma tile_comm (p : Letter w) : Commute (tileSum p r) (spinM (X r)) := by
  apply Commute.sum_left
  intro j _
  rw [sym,reverse_T]
  exact ((spin_commute _).add_left (spin_commute _)).smul_left _

theorem tile_lift (h : r ≤ l) (p : Letter w) (j : ↥(grid w r)) :
    lift h (sym (piece p j)) = sym (act (coord ∘ point j : X w → X l) p) := by
  simp only [sym,map_smul,map_add,piece,reverse_T,← word_rev,act_lift]

lemma tile_mean (h : r ≤ l) (hw : w+3 ∣ r+3) (p : Letter w) (j : ↥(grid w r)) :
    thermal l β (lift h (sym (piece p j))) = obs p l β := by
  rw [← tile_obs h hw p j,tile_lift,piece,act_lift,sym,thermal_smul,heat_add,heat_flip]
  ring

lemma tile_count (hw : w+3 ∣ r+3) : (Fintype.card ↥(grid w r) : ℝ) * V w = V r := by
  rw [Fintype.card_coe]
  exact EndWindow.grid_volume hw

end FTOD.CD
