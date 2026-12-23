import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC05Ext2
import Conjectures.Bsd.ClosureP14SignDisplacementSubadditive
import Conjectures.Bsd.ClosureExportRadcomC03ext5e

/-
Soft projections towards sign symmetries, following
openai/math OAI/NumberTheory/BSD/RADCOM/C05/Geom/SignSoft.lean (Apache-2.0,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2). The push along a diagonal
sign is an isometric monotone involution of the flag space commuting with
shifts; this replaces the sign action interface of the source.
-/

namespace Conjectures.Bsd.SoftSignAux
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open ClosureP14SignDisplacementSubadditiveAux

variable {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Finite ι] (s : C.Stack ι)

noncomputable def P (a : ι → ZMod 2) (x : s.total.Flag) : s.total.Flag :=
  (s.diagSign a).pushFlag s.total x

theorem cut_P (a : ι → ZMod 2) (y : s.total.Flag) (t : ℝ) :
    cut (P s a y) t = phi s a (cut y t) :=
  cut_push (X := F (Set.Iic s.total.full)) (phi s a) (phi_mono s a) (phi_invol s a)
    (phi_len_le s a) y t

theorem dist_P (a : ι → ZMod 2) (y z : s.total.Flag) : dist (P s a y) (P s a z) = dist y z :=
  dist_push (X := F (Set.Iic s.total.full)) (phi s a) (phi_mono s a) (phi_invol s a)
    (phi_len_le s a) y z

theorem P_mono (a : ι → ZMod 2) : Monotone (P s a) := fun x y h =>
  le_iff_cut.mpr fun t => by
    rw [cut_P, cut_P]
    exact phi_mono s a (le_iff_cut.mp h t)

theorem P_invol (a : ι → ZMod 2) (x : s.total.Flag) : P s a (P s a x) = x :=
  cut_ext fun t => by rw [cut_P, cut_P, phi_invol]

theorem P_comm (a b : ι → ZMod 2) (x : s.total.Flag) : P s a (P s b x) = P s b (P s a x) :=
  cut_ext fun t => by rw [cut_P, cut_P, cut_P, cut_P, phi_comp, phi_comp, add_comm]

theorem P_inf (a : ι → ZMod 2) (x y : s.total.Flag) : P s a (x ⊓ y) = P s a x ⊓ P s a y := by
  refine le_antisymm (le_inf (P_mono s a inf_le_left) (P_mono s a inf_le_right)) ?_
  have h := P_mono s a (le_inf (P_mono s a (inf_le_left : P s a x ⊓ P s a y ≤ P s a x))
    (P_mono s a (inf_le_right : P s a x ⊓ P s a y ≤ P s a y)))
  rwa [P_invol, P_invol, P_invol] at h

theorem P_sup (a : ι → ZMod 2) (x y : s.total.Flag) : P s a (x ⊔ y) = P s a x ⊔ P s a y := by
  refine le_antisymm ?_ (sup_le (P_mono s a le_sup_left) (P_mono s a le_sup_right))
  have h := P_mono s a (sup_le (P_mono s a (le_sup_left : P s a x ≤ P s a x ⊔ P s a y))
    (P_mono s a (le_sup_right : P s a y ≤ P s a x ⊔ P s a y)))
  rwa [P_invol, P_invol, P_invol] at h

theorem P_shift (a : ι → ZMod 2) (x : s.total.Flag) (t : ℝ) :
    P s a (shift x t) = shift (P s a x) t :=
  cut_ext fun u => by rw [cut_P, cut_shift, cut_shift, cut_P]

theorem P_isom (a : ι → ZMod 2) : Isometry (P s a) :=
  Isometry.of_dist_eq (dist_P s a)

theorem P_halfChord (a : ι → ZMod 2) (x y : s.total.Flag) :
    P s a (halfChord x y) = halfChord (P s a x) (P s a y) := by
  rw [halfChord_eq, halfChord_eq]
  exact Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.map_chord (P_isom s a) x y _

theorem phi_top (a : ι → ZMod 2) : phi s a ⊤ = ⊤ :=
  le_antisymm le_top (by
    have h := phi_mono s a (le_top : phi s a ⊤ ≤ ⊤)
    rwa [phi_invol] at h)

theorem phi_bot (a : ι → ZMod 2) : phi s a ⊥ = ⊥ :=
  le_antisymm (by
    have h := phi_mono s a (bot_le : ⊥ ≤ phi s a ⊥)
    rwa [phi_invol] at h) bot_le

theorem P_zero (a : ι → ZMod 2) : P s a 0 = 0 :=
  cut_ext fun t => by
    rw [cut_P, cut_zero]
    split_ifs
    · exact phi_top s a
    · exact phi_bot s a

theorem P_anchor (a : ι → ZMod 2) (l : ℝ) : P s a (anchor l) = anchor l := by
  unfold anchor
  rw [P_shift, P_zero]

theorem P_size (a : ι → ZMod 2) (x : s.total.Flag) : size (P s a x) = size x := by
  have h := dist_P s a x 0
  rw [P_zero] at h
  rw [← dist_origin, ← dist_origin, h]

theorem P_len (a : ι → ZMod 2) (x : s.total.Flag) : len (P s a x) = len x := by
  rw [len_eq_cut, len_eq_cut]
  congr 1
  funext t
  simp only [tailLen, cut_P, len_eq_of_invol (phi s a) (phi_invol s a) (phi_len_le s a)]

theorem P_simple (a : ι → ZMod 2) {x : s.total.Flag} (h : Simple x) : Simple (P s a x) := by
  unfold Simple at h ⊢
  have e : Set.range (cut (P s a x)) = phi s a '' Set.range (cut x) := by
    ext V
    simp only [Set.mem_range, Set.mem_image, cut_P]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
  rw [e]
  exact h.image _

section
variable (a : ι → ZMod 2) (r : ℝ)

noncomputable def soft (x : s.total.Flag) : s.total.Flag :=
  halfChord (x ⊓ shift (P s a x) r) (x ⊔ shift (P s a x) (-r))

theorem simple_soft {x} (h : Simple x) : Simple (soft s a r x) :=
  let k := P_simple s a h
  Simple.chord (h.inf (k.shift _)) (h.sup (k.shift _)) _

theorem soft_mono : Monotone (soft s a r) :=
  fun _ _ h =>
    let k := P_mono s a h
    chord_mono (inf_le_inf h (shift_le_shift k le_rfl))
      (sup_le_sup h (shift_le_shift k le_rfl)) _

variable (x y : s.total.Flag)

theorem P_soft (b : ι → ZMod 2) :
    P s b (soft s a r x) = soft s a r (P s b x) := by
  simp only [soft, P_halfChord, P_inf, P_sup, P_shift, P_comm s b a x]

theorem half_shift (t : ℝ) :
    shift (halfChord x y) t = halfChord (shift x t) (shift y t) := by
  rw [halfChord_eq, halfChord_eq, chord_shift]
  congr 1
  ring

theorem soft_shift (t : ℝ) :
    soft s a r (shift x t) = shift (soft s a r x) t := by
  rw [soft, P_shift, soft, half_shift]
  simp only [shift_inf, shift_sup, shift_shift, add_comm]

theorem soft_preserves {b : ι → ZMod 2} {t : ℝ}
    (h : P s b x ≤ shift x t) :
    P s b (soft s a r x) ≤ shift (soft s a r x) t := by
  rw [P_soft, ← soft_shift]
  exact soft_mono s a r h

theorem sort_sup :
    x ⊔ shift (P s a x) r =
      shift (P s a (x ⊔ shift (P s a x) (-r))) r := by
  rw [P_sup, P_shift, P_invol, shift_sup, shift_shift, neg_add_cancel,
    shift_zero, sup_comm]

theorem len_soft : len (soft s a r x) = len x := by
  have h := len_val x (shift (P s a x) r)
  rw [sort_sup, len_shift, len_shift, P_len, P_len] at h
  rw [soft, len_halfChord]
  linarith

theorem gap_soft : gap (soft s a r x) (soft s a r y) ≤ gap x y := by
  rw [gap_eq, gap_eq, len_soft]
  refine sub_le_sub_left ?_ _
  exact (len_soft s a r (x ⊓ y)).ge.trans (len_mono
    (le_inf (soft_mono s a r inf_le_left) (soft_mono s a r inf_le_right)))

theorem d1_soft : d1 (soft s a r x) (soft s a r y) ≤ d1 x y := by
  rw [d1_eq, d1_eq]
  exact add_le_add (gap_soft ..) (gap_soft ..)

theorem dist_soft : dist (soft s a r x) (soft s a r y) ≤ dist x y := by
  have h := dist_sq_sort x (shift (P s a x) r) y (shift (P s a y) r)
  rw [sort_sup, sort_sup s a r y, dist_shift, dist_shift, dist_P, dist_P] at h
  refine (dist_halfChord_le ..).trans ?_
  have avg {u v w : ℝ} (hw : 0 ≤ w) (h : u^2 + v^2 ≤ w^2 + w^2) :
      (u+v)/2 ≤ w := le_of_sq_le_sq (by linarith [sq_nonneg (u-v)]) hw
  exact avg dist_nonneg h

theorem d1_move :
    d1 x (soft s a r x) ≤ len (x ⊔ shift (P s a x) (-r)) - len x := by
  let p := x ⊓ shift (P s a x) r
  let q := x ⊔ shift (P s a x) (-r)
  have pq : p ≤ x := inf_le_left
  have k := gap_chord_le p q x x halfTime
  rw [show chord p q halfTime = soft s a r x from rfl, chord_same, coe_halfTime, gap_eq, gap_eq,
    inf_of_le_left pq, gap_eq, inf_of_le_right (show x ≤ q from le_sup_left), len_soft] at k
  change _ ≤ len q - len x
  rw [d1_eq, gap_eq, gap_eq, inf_comm, len_soft]
  linarith

variable {r}

theorem soft_cost (hr : 0 ≤ r) :
    r * d1 x (soft s a r x) ≤ size x ^ 2 - size (soft s a r x) ^ 2 := by
  apply (mul_le_mul_of_nonneg_left (d1_move s a r x) hr).trans
  have h := dist_sq_sort x (shift (P s a x) r) 0 0
  rw [inf_idem, sup_idem, sort_sup] at h
  simp only [dist_origin, size_sq_shift, P_size, P_len, one_mul] at h
  rw [le_sub_comm, soft, halfChord_eq]
  apply (size_sq_chord_le ..).trans
  rw [coe_halfTime]
  exact (sub_le_self _ (by positivity)).trans (by linarith)

theorem P_soft_le (hr : 0 ≤ r) :
    P s a (soft s a r x) ≤ shift (soft s a r x) r := by
  rw [P_soft, soft, P_invol, soft, half_shift, shift_inf, shift_sup,
    shift_shift, shift_shift, neg_add_cancel, shift_zero, inf_comm, sup_comm]
  refine chord_mono (inf_le_inf le_rfl ?_) (sup_le_sup ?_ le_rfl) _
  · simpa using (shift_le_shift (le_refl (P s a x)) (add_nonneg hr hr))
  · exact shift_le_shift le_rfl (by linarith)

theorem soft_fix (h : P s a x ≤ shift x r) : soft s a r x = x := by
  have h₁ := P_mono s a h
  have h₂ := shift_le_shift h (le_refl (-r))
  rw [P_invol, P_shift] at h₁
  rw [shift_shift, add_neg_cancel, shift_zero] at h₂
  rw [soft, inf_of_le_left h₁, sup_of_le_left h₂, halfChord_self]

theorem soft_anchor (hr : 0 ≤ r) (l : ℝ) : soft s a r (anchor l) = anchor l :=
  soft_fix s a _ (by rw [P_anchor]; simpa using shift_le_shift (le_refl (anchor l : s.total.Flag)) hr)

theorem soft_inCap (hr : 0 ≤ r) {l h} (hx : InCap l h x) :
    InCap l h (soft s a r x) :=
  ⟨(soft_anchor s a hr _).ge.trans (soft_mono s a _ hx.1),
    (soft_mono s a _ hx.2).trans (soft_anchor s a hr _).le⟩

theorem dispSign_soft (r) (b) :
    Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign s (soft s a r x) b ≤
      Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign s x b := by
  unfold Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign
  change dist (soft s a r x) (P s b (soft s a r x)) ≤ dist x (P s b x)
  rw [P_soft]
  exact dist_soft ..

end

variable {κ : Type} (r : ℝ)

noncomputable def soften (p : κ → ι → ZMod 2) (ks : List κ) (x : s.total.Flag) : s.total.Flag :=
  ks.foldl (fun y k => soft s (p k) r y) x

variable (p : κ → ι → ZMod 2) (ks : List κ) (x y : s.total.Flag)

theorem soften_nil : soften s r p [] x = x := rfl

theorem soften_cons (k) :
    soften s r p (k :: ks) x = soften s r p ks (soft s (p k) r x) := rfl

theorem simple_soften (hx : Simple x) : Simple (soften s r p ks x) := by
  induction ks generalizing x with
  | nil => exact hx
  | cons k ks ih => rw [soften_cons]; exact ih _ (simple_soft s _ _ hx)

theorem d1_soften :
    d1 (soften s r p ks x) (soften s r p ks y) ≤ d1 x y := by
  induction ks generalizing x y with
  | nil => exact le_rfl
  | cons k ks ih => rw [soften_cons, soften_cons]; exact (ih ..).trans (d1_soft ..)

theorem dist_soften :
    dist (soften s r p ks x) (soften s r p ks y) ≤ dist x y := by
  induction ks generalizing x y with
  | nil => exact le_rfl
  | cons k ks ih => rw [soften_cons, soften_cons]; exact (ih ..).trans (dist_soft ..)

theorem dispSign_soften (a) :
    Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign s (soften s r p ks x) a ≤
      Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign s x a := by
  induction ks generalizing x with
  | nil => exact le_rfl
  | cons k ks ih => rw [soften_cons]; exact (ih ..).trans (dispSign_soft ..)

theorem soften_preserves {a} {t} (h : P s a x ≤ shift x t) :
    P s a (soften s r p ks x) ≤ shift (soften s r p ks x) t := by
  induction ks generalizing x with
  | nil => exact h
  | cons k ks ih => rw [soften_cons]; exact ih _ (soft_preserves _ _ _ _ h)

variable {r}

theorem P_soften_le (hr : 0 ≤ r) {k} (h : k ∈ ks) :
    P s (p k) (soften s r p ks x) ≤ shift (soften s r p ks x) r := by
  induction ks generalizing x with
  | nil => simp at h
  | cons j ks ih =>
    rw [soften_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact soften_preserves _ _ _ _ _ (P_soft_le _ _ _ hr)
    · exact ih _ h

theorem soften_inCap (hr : 0 ≤ r) {l h} (hx : InCap l h x) :
    InCap l h (soften s r p ks x) := by
  induction ks generalizing x with
  | nil => exact hx
  | cons k ks ih => rw [soften_cons]; exact ih _ (soft_inCap _ _ _ hr hx)

theorem soften_deletion (hr : 0 ≤ r) {G : Type} [Fintype G] [DecidableEq G] (g : κ → G) :
    r * ∑ i, d1 (soften s r p ks x)
      (soften s r p (ks.filter (fun k => decide (g k ≠ i))) x) ≤
      size x ^ 2 - size (soften s r p ks x) ^ 2 := by
  induction ks generalizing x with
  | nil => simp [soften]
  | cons k ks ih =>
    let y := soft s (p k) r x
    let t (l : List κ) (x : s.total.Flag) (i : G) :=
      d1 (soften s r p l x) (soften s r p (l.filter (fun k => decide (g k ≠ i))) x)
    have step (i : G) :
        t (k :: ks) x i ≤ t ks y i + if g k = i then d1 x y else 0 := by
      unfold t
      rw [soften_cons]
      by_cases e : g k = i
      · rw [ite_eq_left e, List.filter_cons_of_neg (by simp [e]), d1_comm x]
        exact (d1_triangle ..).trans (add_le_add le_rfl (d1_soften ..))
      · rw [ite_eq_right e, List.filter_cons_of_pos (by simp [e]), add_zero]
        exact le_rfl
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => step i) hr).trans
    rw [Finset.sum_add_distrib,
      show (∑ i, if g k = i then d1 x y else 0) = d1 x y by simp,
      mul_add, soften_cons]
    exact (add_le_add (ih y) (soft_cost s (p k) x hr)).trans (by dsimp [y]; linarith)

end Conjectures.Bsd.SoftSignAux

open Conjectures.Bsd.SoftSignAux in
theorem Conjectures.Bsd.ClosureP14SoftSignProjection : (∀ (C : Conjectures.Bsd.SeedC03.Sheet) [C.Length] [C.Complete] (ι κ G : Type) [Finite ι] [Fintype G] [DecidableEq G] (S : C.Stack ι) (r : ℝ) (p : κ → ι → ZMod 2) (g : κ → G) (T : List κ → S.total.Flag → S.total.Flag), 0 ≤ r → (∀ (ks : List κ) (x : S.total.Flag), T ks x = ks.foldl (fun (z : S.total.Flag) (k : κ) => Conjectures.Bsd.SeedC03.HeckeWeil.AR.halfChord (z ⊓ Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift ((S.diagSign (p k)).pushFlag S.total z) r) (z ⊔ Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift ((S.diagSign (p k)).pushFlag S.total z) (-r))) x) → ∀ (ks : List κ) (x y : S.total.Flag), (Conjectures.Bsd.SeedC03.ShaFiniteness.Simple x → Conjectures.Bsd.SeedC03.ShaFiniteness.Simple (T ks x)) ∧ (∀ l h : ℝ, Conjectures.Bsd.SeedC03.HeckeWeil.AR.InCap l h x → Conjectures.Bsd.SeedC03.HeckeWeil.AR.InCap l h (T ks x)) ∧ (dist (T ks x) (T ks y) ≤ dist x y) ∧ (∀ a : ι → ZMod 2, Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign S (T ks x) a ≤ Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign S x a) ∧ (∀ k ∈ ks, ((S.diagSign (p k)).pushFlag S.total (T ks x)) ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift (T ks x) r) ∧ (r * (Finset.univ.sum fun i : G => Conjectures.Bsd.SeedC03.HeckeWeil.AR.d1 (T ks x) (T (ks.filter (fun k => decide (g k ≠ i))) x)) ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.size x ^ 2 - Conjectures.Bsd.SeedC03.HeckeWeil.AR.size (T ks x) ^ 2)) := by
  intro C _ _ ι κ G _ _ _ S r p g T hr hT ks x y
  have e : ∀ (l : List κ) (z : S.total.Flag), T l z = soften S r p l z := fun l z => hT l z
  simp only [e]
  refine ⟨simple_soften S r p ks x, fun l h hx => soften_inCap S p ks x hr hx,
    dist_soften S r p ks x y, fun a => dispSign_soften S r p ks x a,
    fun k hk => P_soften_le S p ks x hr hk, soften_deletion S p ks x hr g⟩
