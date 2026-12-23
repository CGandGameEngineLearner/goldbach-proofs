import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13b

/-!
Task L-bsd-closure-p14-sign-displacement-subadditive.
The diagonal sign arrows compose elementwise (sign a after sign b is sign a+b, and sign 0 fixes the
total fiber), so each one acts on the cut interval of the total object as a monotone involution that
does not increase length (Arr.len_map_add); hence it keeps length and meets. Pushing a flag along it
keeps cuts (cut_assemble), shifts, gaps (integral_gap_cut), calls and area, so by area_bt the push is
an isometry, and the triangle inequality gives the claim. Uses Ob.sumAll_apply, Stack.pr_inc_apply,
Stack.sum_inc_pr_apply from the imported modules.
-/

namespace ClosureP14SignDisplacementSubadditiveAux

universe u

open Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem len_eq_of_invol {L : Type u} [RankLat L] (φ : L → L)
    (hinv : ∀ U, φ (φ U) = U) (hle : ∀ U, len (φ U) ≤ len U) (U : L) :
    len (φ U) = len U := by
  refine le_antisymm (hle U) ?_
  have h := hle (φ U)
  rwa [hinv] at h

open Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem inf_of_invol {L : Type u} [RankLat L] (φ : L → L) (hmono : Monotone φ)
    (hinv : ∀ U, φ (φ U) = U) (U V : L) : φ (U ⊓ V) = φ U ⊓ φ V := by
  refine le_antisymm (le_inf (hmono inf_le_left) (hmono inf_le_right)) ?_
  have h := hmono (le_inf (hmono (inf_le_left : φ U ⊓ φ V ≤ φ U))
    (hmono (inf_le_right : φ U ⊓ φ V ≤ φ V)))
  simp only [hinv] at h
  exact h

open Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem continuous_of_invol {L : Type u} [RankLat L] (φ : L → L) (hmono : Monotone φ)
    (hinv : ∀ U, φ (φ U) = U) (hle : ∀ U, len (φ U) ≤ len U) : Continuous φ := by
  have hlen := len_eq_of_invol φ hinv hle
  have hinf := inf_of_invol φ hmono hinv
  have hd : ∀ U V, dist (φ U) (φ V) = dist U V := by
    intro U V
    simp only [dist_eq_d1, d1_eq, gap_eq, ← hinf, hlen]
  exact (Isometry.of_dist_eq hd).continuous

open Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem isFil_push {X : Type u} [Flags X] (φ : Obj X → Obj X) (hmono : Monotone φ)
    (hinv : ∀ U, φ (φ U) = U) (hle : ∀ U, len (φ U) ≤ len U) (x : X) :
    IsFil (fun t => φ (cut x t)) where
  anti := fun _ _ h => hmono (antitone_cut x h)
  left := fun t =>
    (continuous_of_invol φ hmono hinv hle).continuousAt.comp_continuousWithinAt (cut_left x t)
  tail := by
    have h := (isFil_cut x).tail
    have e : (fun t : ℝ => (1 + |t|) * tailLen (fun t => φ (cut x t)) t) =
        (fun t : ℝ => (1 + |t|) * tailLen (cut x) t) := by
      funext t
      simp only [tailLen, len_eq_of_invol φ hinv hle]
    rw [e]
    exact h

open Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem cut_push {X : Type u} [Flags X] (φ : Obj X → Obj X) (hmono : Monotone φ)
    (hinv : ∀ U, φ (φ U) = U) (hle : ∀ U, len (φ U) ≤ len U) (x : X) (t : ℝ) :
    cut (assemble X (fun t => φ (cut x t))) t = φ (cut x t) :=
  congrFun (cut_assemble (isFil_push φ hmono hinv hle x)) t

open Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem dist_push_aux {X : Type u} [Flags X] [CutTheory X] [LawTheory X] (φ : Obj X → Obj X)
    (hlen : ∀ U, len (φ U) = len U) (hinf : ∀ U V, φ (U ⊓ V) = φ U ⊓ φ V)
    (Φ : X → X) (hΦ : ∀ (z : X) (t : ℝ), cut (Φ z) t = φ (cut z t)) (x y : X) :
    dist (Φ x) (Φ y) = dist x y := by
  have hshift : ∀ (z : X) (r : ℝ), Φ (shift z r) = shift (Φ z) r := by
    intro z r
    apply cut_ext
    intro t
    rw [hΦ, cut_shift, cut_shift, hΦ]
  have hgap : ∀ z w : X, gap (Φ z) (Φ w) = gap z w := by
    intro z w
    rw [← integral_gap_cut (Φ z) (Φ w), ← integral_gap_cut z w]
    simp only [hΦ, gap_eq, ← hinf, hlen]
  have hcall : ∀ (z w : X) (r : ℝ), call (Φ z) (Φ w) r = call z w r := by
    intro z w r
    show gap (Φ w) (shift (Φ z) r) = gap w (shift z r)
    rw [← hshift, hgap]
  have harea : area (Φ x) (Φ y) = area x y := by
    unfold area
    simp only [hcall]
  have h2 : dist (Φ x) (Φ y) ^ 2 = dist x y ^ 2 := by
    rw [← area_bt (Φ x) (Φ y), ← area_bt x y, harea]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h2

open Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem dist_push {X : Type u} [Flags X] [CutTheory X] [LawTheory X] (φ : Obj X → Obj X)
    (hmono : Monotone φ) (hinv : ∀ U, φ (φ U) = U) (hle : ∀ U, len (φ U) ≤ len U) (x y : X) :
    dist (assemble X (fun t => φ (cut x t))) (assemble X (fun t => φ (cut y t))) = dist x y :=
  dist_push_aux φ (len_eq_of_invol φ hinv hle) (inf_of_invol φ hmono hinv)
    (fun z => assemble X (fun t => φ (cut z t))) (cut_push φ hmono hinv hle) x y

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem diag_apply {C : Sheet} {ι : Type} [Fintype ι] (s : C.Stack ι) (g : ι → C.Arr)
    (x : C.El) : s.diag s g x = ∑ i, s.inc i (g i (s.pr i x)) := by
  unfold Stack.diag
  rw [Ob.sumAll_apply (X := s.total) (Y := s.total)
    (f := fun i => Arr.comp (Arr.comp (s.inc i) (g i)) (s.pr i))
    (fun i => ⟨(s.pr_on i).src, (s.inc_on i).tgt⟩)]
  rfl

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem pr_diag_apply {C : Sheet} {ι : Type} [Fintype ι] (s : C.Stack ι) (g : ι → C.Arr)
    (i : ι) (x : C.El) : s.pr i (s.diag s g x) = (s.part i).id (g i (s.pr i x)) := by
  classical
  rw [diag_apply, map_sum, Finset.sum_eq_single i]
  · rw [Stack.pr_inc_apply, ite_eq_left rfl]
  · intro j _ hji
    rw [Stack.pr_inc_apply, ite_eq_right (Ne.symm hji)]
  · intro h
    exact absurd (Finset.mem_univ i) h

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem diag_diag_apply {C : Sheet} {ι : Type} [Fintype ι] (s : C.Stack ι) (g h : ι → C.Arr)
    (x : C.El) :
    s.diag s g (s.diag s h x) = ∑ i, s.inc i (g i ((s.part i).id (h i (s.pr i x)))) := by
  rw [diag_apply]
  simp only [pr_diag_apply]

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem diagSign_comp_apply {C : Sheet} {ι : Type} [Fintype ι] (s : C.Stack ι)
    (a b : ι → ZMod 2) (x : C.El) :
    s.diagSign a (s.diagSign b x) = s.diagSign (a + b) x := by
  unfold Stack.diagSign
  rw [diag_diag_apply, diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hid : ∀ z, (s.part i).id z = C.pr (s.part i) z := fun _ => rfl
  have hneg : ∀ z, (-(s.part i).id) z = -(C.pr (s.part i) z) := fun _ => rfl
  have hpp : ∀ z, C.pr (s.part i) (C.pr (s.part i) z) = C.pr (s.part i) z :=
    fun z => C.pr_self _ (C.pr_mem _ z)
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases Conjectures.Bsd.SeedC05.PermCharge.eq_zero_or_one (a i) with ha | ha <;>
    rcases Conjectures.Bsd.SeedC05.PermCharge.eq_zero_or_one (b i) with hb | hb <;>
    simp [Pi.add_apply, ha, hb, hid, hneg, hpp, h10, h11]

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem diagSign_zero_apply {C : Sheet} {ι : Type} [Fintype ι] (s : C.Stack ι) {x : C.El}
    (hx : x ∈ C.fiber s.total) : s.diagSign 0 x = x := by
  unfold Stack.diagSign
  rw [diag_apply]
  calc _ = ∑ i, s.inc i (s.pr i x) := Finset.sum_congr rfl fun i _ => by
        congr 1
        rw [ite_eq_left (show (0 : ι → ZMod 2) i = 0 from rfl)]
        have h := C.tgt_rule (s.pr i).good x
        rw [(s.pr_on i).tgt] at h
        exact C.pr_self _ h
    _ = s.total.id x := s.sum_inc_pr_apply x
    _ = x := C.pr_self _ hx

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem map_le_total {C : Sheet} {ι : Type} [Finite ι] (s : C.Stack ι) (c : ι → ZMod 2)
    (W : C.Cut) : (s.diagSign c).map W ≤ s.total.full := by
  intro y hy
  obtain ⟨w, _, rfl⟩ := AddSubgroup.mem_map.mp hy
  exact C.tgt_rule (s.diagSign c).good w

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem map_mono_cut {C : Sheet} (f : C.Arr) {V W : C.Cut} (h : V ≤ W) :
    f.map V ≤ f.map W := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := AddSubgroup.mem_map.mp hy
  exact AddSubgroup.mem_map.mpr ⟨v, h hv, rfl⟩

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem map_comp_sign {C : Sheet} {ι : Type} [Finite ι] (s : C.Stack ι) (a b : ι → ZMod 2)
    (W : C.Cut) : (s.diagSign a).map ((s.diagSign b).map W) = (s.diagSign (a + b)).map W := by
  cases nonempty_fintype ι
  apply le_antisymm
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := AddSubgroup.mem_map.mp hy
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hz
    exact AddSubgroup.mem_map.mpr ⟨w, hw, (diagSign_comp_apply s a b w).symm⟩
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hy
    exact AddSubgroup.mem_map.mpr
      ⟨_, AddSubgroup.mem_map.mpr ⟨w, hw, rfl⟩, diagSign_comp_apply s a b w⟩

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem map_zero_sign {C : Sheet} {ι : Type} [Finite ι] (s : C.Stack ι) {V : C.Cut}
    (hV : V ≤ s.total.full) : (s.diagSign 0).map V = V := by
  cases nonempty_fintype ι
  apply le_antisymm
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := AddSubgroup.mem_map.mp hy
    rw [diagSign_zero_apply s (hV hv)]
    exact hv
  · intro y hy
    exact AddSubgroup.mem_map.mpr ⟨y, hy, diagSign_zero_apply s (hV hy)⟩

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
/-- The action of a diagonal sign on the cut interval of the total object. -/
noncomputable def phi {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Finite ι]
    (s : C.Stack ι) (c : ι → ZMod 2) (V : Set.Iic s.total.full) : Set.Iic s.total.full :=
  s.total.full.bound ((s.diagSign c).map V.1)

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem phi_val {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Finite ι]
    (s : C.Stack ι) (c : ι → ZMod 2) (V : Set.Iic s.total.full) :
    (phi s c V).1 = (s.diagSign c).map V.1 :=
  inf_eq_left.mpr (map_le_total s c V.1)

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem phi_mono {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Finite ι]
    (s : C.Stack ι) (c : ι → ZMod 2) : Monotone (phi s c) := by
  intro V W h
  show (phi s c V).1 ≤ (phi s c W).1
  rw [phi_val, phi_val]
  exact map_mono_cut _ h

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem phi_comp {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Finite ι]
    (s : C.Stack ι) (a b : ι → ZMod 2) (V : Set.Iic s.total.full) :
    phi s a (phi s b V) = phi s (a + b) V := by
  apply Subtype.ext
  rw [phi_val, phi_val, phi_val, map_comp_sign]

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem phi_zero {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Finite ι]
    (s : C.Stack ι) (V : Set.Iic s.total.full) : phi s 0 V = V := by
  apply Subtype.ext
  rw [phi_val]
  exact map_zero_sign s V.2

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem phi_invol {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Finite ι]
    (s : C.Stack ι) (c : ι → ZMod 2) (V : Set.Iic s.total.full) :
    phi s c (phi s c V) = V := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  have hcc : c + c = 0 := funext fun i => h2 (c i)
  rw [phi_comp, hcc, phi_zero]

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
theorem phi_len_le {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Finite ι]
    (s : C.Stack ι) (c : ι → ZMod 2) (V : Set.Iic s.total.full) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (phi s c V).1 ≤
      Conjectures.Bsd.SeedC03.HeckeWeil.AR.len V.1 := by
  rw [phi_val]
  have h1 := Arr.len_map_add (s.diagSign c) (U := V.1) V.2
  have h2 := Cut.len_nonneg (V.1 ⊓ (s.diagSign c).ker)
  linarith

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
  Conjectures.Bsd.SeedC03.ShaFiniteness in
theorem main {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Finite ι] (s : C.Stack ι)
    (x : s.total.Flag) (a b : ι → ZMod 2) :
    Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign s x (a + b) ≤
      Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign s x a +
        Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign s x b := by
  have hcut : ∀ (c : ι → ZMod 2) (y : s.total.Flag) (t : ℝ),
      cut ((s.diagSign c).pushFlag s.total y) t = phi s c (cut y t) := fun c y t =>
    cut_push (X := F (Set.Iic s.total.full)) (phi s c) (phi_mono s c) (phi_invol s c)
      (phi_len_le s c) y t
  have hdist : ∀ (c : ι → ZMod 2) (y z : s.total.Flag),
      dist ((s.diagSign c).pushFlag s.total y) ((s.diagSign c).pushFlag s.total z) =
        dist y z := fun c y z =>
    dist_push (X := F (Set.Iic s.total.full)) (phi s c) (phi_mono s c) (phi_invol s c)
      (phi_len_le s c) y z
  have hcomp : (s.diagSign (a + b)).pushFlag s.total x =
      (s.diagSign a).pushFlag s.total ((s.diagSign b).pushFlag s.total x) := by
    apply cut_ext
    intro t
    rw [hcut, hcut, hcut, phi_comp]
  unfold Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign
  rw [hcomp]
  calc dist x ((s.diagSign a).pushFlag s.total ((s.diagSign b).pushFlag s.total x))
      ≤ dist x ((s.diagSign a).pushFlag s.total x) +
        dist ((s.diagSign a).pushFlag s.total x)
          ((s.diagSign a).pushFlag s.total ((s.diagSign b).pushFlag s.total x)) :=
        dist_triangle _ _ _
    _ = dist x ((s.diagSign a).pushFlag s.total x) +
        dist x ((s.diagSign b).pushFlag s.total x) := by
        rw [hdist]

end ClosureP14SignDisplacementSubadditiveAux

theorem Conjectures.Bsd.ClosureP14SignDisplacementSubadditive : (∀ (C : Conjectures.Bsd.SeedC03.Sheet) [C.Length] [C.Complete] (ι : Type) [Finite ι] (s : C.Stack ι) (x : s.total.Flag) (a b : ι → ZMod 2), Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign s x (a + b) ≤ Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign s x a + Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign s x b) := by
  intro C _ _ ι _ s x a b
  exact ClosureP14SignDisplacementSubadditiveAux.main s x a b
