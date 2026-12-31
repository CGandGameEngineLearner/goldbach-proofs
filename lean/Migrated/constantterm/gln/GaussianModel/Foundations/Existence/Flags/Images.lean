-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Existence.Flags.Basic

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
open scoped symmDiff Classical
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {y y' z z' w : Flag α} {a b c s t : ℝ} {f g : Op α}

instance : Monoid (Op α) where
  one := ⟨fun A => A, rfl, fun _ _ => le_rfl⟩
  mul f g := ⟨fun A => f (g A), by simp, fun _ _ => (f.exc_le ..).trans (g.exc_le ..)⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem Op.mul_apply (f g : Op α) (A) : (f * g) A = f (g A) := rfl
@[simp] theorem Op.one_apply (A) : (1 : Op α) A = A := rfl

theorem Op.rk_eq (h : f ⊤ = ⊤) (A) : rk (f A) = rk A := (f.rk_le A).antisymm (by have := f.exc_le ⊤ A; simp only [h, excess_of_ge₂ le_top] at this; linarith)

def Op.toMap (f : Op α) (h : f ⊤ = ⊤) : Map α α := .ofRk f (fun _ _ => f.mono) h (f.rk_eq h)

@[simp] theorem Op.toMap_apply (h A) : f.toMap h A = f A := rfl

theorem push_def (f : Op α) (y t) : push f y t = if t ≤ 0 ∧ f ⊤ ≠ ⊤ then ⊤ else f (y t) := rfl

@[simp] theorem push_apply (p : 0 < t) : push f y t = f (y t) := by simp [push_def, p.not_ge]

theorem push_eq_map (h : f ⊤ = ⊤) (y) : push f y = y.map (f.toMap h) := by ext1; simp [push_def, h]

theorem push_nonneg (f : Op α) (h : 0 ≤ y) : 0 ≤ push f y := const_le_iff.2 (by simp [push_def, step_eq_top h])

@[gcongr] theorem push_mono (f : Op α) (h : y ≤ z) : push f y ≤ push f z := le_def.2 fun t => by simp only [push_def]; split_ifs; exacts [le_rfl, f.mono (h t)]

theorem lawSupportedIn_push (f : Op α) (h : y.LawSupportedIn (Icc 0 b)) (p : 0 ≤ b) : (push f y).LawSupportedIn (Icc 0 b) :=
  lawSupportedIn_Icc_iff₃.2 ⟨push_nonneg f (lawSupportedIn_Icc_iff₃.1 h).1, le_const_iff.2 fun t l => by simp [p.trans_lt l, (lawSupportedIn_Icc_iff.1 h).2 t l]⟩

theorem weight_push (f : Op α) (h : IsWeight y) : IsWeight (push f y) := let ⟨b, p, h⟩ := h.exists_pos; ⟨b, lawSupportedIn_push f h p.le⟩

@[simp] theorem push_one (y : Flag α) : push 1 y = y := by ext1; simp [push_def]

theorem push_mul (f g : Op α) (y) : push (f * g) y = push f (push g y) := by
  ext1 t; by_cases k : g ⊤ = ⊤; · simp [push_def, k]
  have : f (g ⊤) ≠ ⊤ := fun e => k (eq_of_le_of_rk_le le_top (by simpa [e] using f.rk_le (g ⊤)))
  simp only [push_def, Op.mul_apply]; grind

@[simp] theorem push_ind (f : Op α) (A) : push f (ind A) = ind (f A) :=
  ext_pos (push_nonneg f (weight_nonneg (.ind A))) (weight_nonneg (.ind _)) fun t p => by simp [p, ind_apply, p.not_ge, apply_ite f]

theorem in_push {P : α → Prop} (top : P ⊤) (h : ∀ t, P (f (y t))) (t) : P (push f y t) := by rw [push_def]; split_ifs; exacts [top, h t]

theorem dist_push_le (f : Op α) (y z) : dist (push f y) (push f z) ≤ dist y z :=
  (integrates_dist ..).le (integrates_dist ..) fun t => by simp only [push_def]; split_ifs; exacts [by simp, f.dist_le ..]

@[fun_prop] theorem continuous_push (f : Op α) : Continuous (push f) := (LipschitzWith.mk_one (dist_push_le f)).continuous

open Nullstellensatz in
theorem push_times [CompleteSpace α] (hy : IsWeight y) (hz : IsWeight z) (hy' : IsWeight y') (hz' : IsWeight z') (sup : ∀ A B, f (A ⊔ B) = f A ⊔ f B)
    (e : ∀ a > 0, ∀ b > 0, f (y a ⊓ z b) = y' a ⊓ z' b) : push f (times y z) = times y' z' := by
  refine le_antisymm (le_of_lt_steps fun s t l => ?_) (times_le hy' hz' fun a p b q => ?_)
  · obtain p | p := le_or_gt s 0; · simp [(hy'.times hz').eq_top p]
    rw [push_apply (p.trans l)]
    exact times_induction hy hz (p := fun X => f X ≤ _) (isClosed_le f.continuous continuous_const) (by simp) (fun _ _ x y => sup .. ▸ sup_le x y) (p.trans l) l
      fun a p b q l => e a p b q ▸ inf_le_times hy' hz' p.le q.le l
  · obtain l | l := le_or_gt (a * b) 0; · simp [(weight_push f (hy.times hz)).eq_top l]
    rw [push_apply l, ← e a (pos_of_mul_pos_left l q) b (pos_of_mul_pos_right l p)]; exact f.mono (inf_le_times hy hz p q le_rfl)

section
variable {A B X Y : α}
attribute [local instance] RankLattice.isModular

theorem idem_sup_ker (h : IsCompl A B) (X) : idem A B X ⊔ B = X ⊔ B := by rw [idem, inf_sup_assoc_of_le _ le_sup_right, h.sup_eq_top, inf_top_eq]

theorem idem_of_le (h : IsCompl A B) (l : X ≤ A) : idem A B X = X := by rw [idem, sup_inf_assoc_of_le _ l, h.symm.inf_eq_bot, sup_bot_eq]

theorem idem_le_iff (h : IsCompl A B) (l : Y ≤ A) : idem A B X ≤ Y ↔ X ≤ Y ⊔ B :=
  ⟨fun k => le_sup_left.trans (idem_sup_ker h X ▸ sup_le_sup_right k B), fun k => (inf_le_inf_right A (sup_le k le_sup_right)).trans_eq (idem_of_le h l)⟩

end

variable {L L' : Lin} {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {V V' : Set T} {S : Set Site}

section
variable [Ranked L] [Ranked L'] (u : Label L T) {X Y : L.Sub Unit}

theorem cut_apply (V X) : cut u V X = (X ⊔ u Vᶜ) ⊓ u V := rfl
theorem inf_le_cut (V X) : X ⊓ u V ≤ cut u V X := inf_le_inf_right _ le_sup_left
@[simp] theorem cut_top (V) : cut u V ⊤ = u V := by simp [cut_apply]
@[simp] theorem cut_univ : cut u univ = 1 := Op.ext (funext fun X => by simp [cut_apply])
variable {u} in
theorem cut_mem {P : Class L} (o : u.In P) (h : P X) : P (cut u V X) := P.inf (P.sup h (o _)) (o _)

variable {u} in
theorem push_cut_mem {P : Class L} {y : RankOneConstantFlag L} (o : u.In P) (h : ∀ t, P (y t)) (t) : P (push (cut u V) y t) := in_push (P := (P ·)) P.top (fun t => cut_mem o (h t)) t

variable (h : MeasurableSet V) (h' : MeasurableSet V')
include h

variable {u} in
theorem cut_of_inv (i : u.Inv X) : cut u V X = X ⊓ u V := by
  refine le_antisymm ((idem_le_iff (u.isCompl h) inf_le_right).2 ((Label.inv_iff.1 i V h).trans ?_)) (inf_le_cut ..)
  exact sup_le_sup (inf_le_inf_left _ fun x m => Lin.Sub.mem_pow.1 m ()) (inf_le_of_right_le fun x m => Lin.Sub.mem_pow.1 m ())

include h'

end

variable [Tensor L] {u : Label L T} {X Y : L.Sub Unit} {y z w : RankOneConstantFlag L}

variable (h : MeasurableSet V) (h' : MeasurableSet V') (o : u.In (On S))
include h o

include h'

end GaussianFoundations.Existence.Flags
