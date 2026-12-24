import Mathlib
import Conjectures.Bsd.ClosureP14PermService.Matrices
import Conjectures.Bsd.ClosureP14PermService.Width

noncomputable section

/- Convert the category separation tests to bounds on repeated flags and then to Walsh sign tests. -/

section P14SepGrid

namespace Conjectures.Bsd.SeedC02.Sep

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

lemma eps_pos (p : ℕ) : 0 < eps p := by unfold eps; positivity

lemma eps_le_one (p : ℕ) : eps p ≤ 1 := by
  simpa only [div_one] using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num)
    (show 1 ≤ (p : ℝ) + 1 from le_add_of_nonneg_left (by positivity))

lemma mesh_pos (p : ℕ) : 0 < mesh p := div_pos (eps_pos _) (by norm_num)

def grid (p : ℕ) : Levels :=
  Levels.uniform (steps p) (-20) (mesh p) (mesh_pos _)

lemma grid_jump (p : ℕ) (i) : (grid p).jump i = mesh p :=
  Levels.uniform_jump ..

lemma grid_lo (p : ℕ) : (grid p).lo = -20 := Levels.uniform_lo ..

lemma grid_hi (p : ℕ) : (grid p).hi = 20 := by
  rw [grid, Levels.uniform_hi, steps_eq, mesh, eps]
  push_cast
  field_simp
  ring

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]
  {g : Levels} {x y : X} {δ : ℝ}

private lemma pair_exp (step : ∀ i, g.jump i = δ)
    (hx : g.Supports x) (hy : g.Supports y) :
    pair x y = g.lo * len y + δ * g.lo * (∑ i, len (g.sample x i)) +
      δ ^ 2 * ∑ i, ∑ j, len (g.sample x i ⊓ g.sample y j) := by
  rw [hx.pair_eq]
  simp_rw [pair_comm _ y, hy.pair_ind_eq, step,
    inf_comm (cut y _), ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold Levels.sample
  ring

lemma distSq_sample (step : ∀ i, g.jump i = δ)
    (hx : g.Supports x) (hy : g.Supports y) :
    distSq δ (g.sample x) (g.sample y) = dist x y ^ 2 := by
  have e : dist x y ^ 2 = pair x x + pair y y - pair x y - pair y x := by
    rw [pair_self, pair_self, pair_comm y x]
    unfold pair
    ring
  rw [e, pair_exp step hx hx, pair_exp step hy hy, pair_exp step hx hy, pair_exp step hy hx]
  simp only [distSq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

lemma distSq_eq (step : ∀ i, g.jump i = δ)
    {a b : Fin g.n → Obj X} (ha : Antitone a) (hb : Antitone b) :
    distSq δ a b = dist (g.flag a) (g.flag b) ^ 2 := by
  rw [← distSq_sample step (g.supports_flag _) (g.supports_flag _)]
  have e : g.sample (g.flag a) = a := funext (g.cut_flag ha)
  have f : g.sample (g.flag b) = b := funext (g.cut_flag hb)
  rw [e, f]

end Conjectures.Bsd.SeedC02.Sep

end P14SepGrid

section P14Mixing

namespace Conjectures.Bsd.SeedC03.Sheet.Ob
variable {C : Sheet} {ι κ : Type*} [Finite ι] [Finite κ] {K : Type*} [Field K] [C.Linear K] (X : C.Ob)

theorem map_mtrx_box_le (M : Matrix ι κ K) {U : C.Cut} (h : U ≤ X.full) :
    (X.mtrx M).map ((X.colsStack κ).box (fun _ => U)) ≤
      (X.colsStack ι).box (fun _ => U) := by
  rw [mtrx,Stack.map_mat_box_le_iff]
  · exact fun i j => (C.scalar K (M i j)).stable X U h
  · exact fun i j => X.sca_on _

end Conjectures.Bsd.SeedC03.Sheet.Ob

namespace Conjectures.Bsd.SeedC05.Permutations
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC10C13b
open scoped BigOperators
open Real PermCharge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC02.Sep Sheet

variable {D k : ℕ}

variable {C : Sheet} [C.Linear ℚ] (A : C.Ob)

variable [C.Length] [C.Complete]

def onRows (f : Mixer k D) : (rows A k D).total.Flag → (rows A k D).total.Flag :=
  (rowMix A f).pushFlag _

theorem via_onRows (f : Mixer k D) :
    ViaEmbed 1 (rowMix A f).map (onRows A f) :=
  (rowMix_iso A f).via (rowMix_on ..)

theorem onRows_trans (f g : Mixer k D) (y) :
    onRows A (f.trans g) y = onRows A g (onRows A f y) := by
  rw [onRows, rowMix_trans, Arr.pushFlag_comp (rowMix_on ..) (rowMix_iso ..).epi]
  rfl

def rep (k : ℕ) (x : (row A D).total.Flag) : (rows A k D).total.Flag :=
  (rows A k D).boxFlag (fun _ => x)

variable (x : (row A D).total.Flag)

def cost (f : Mixer k D) : ℝ :=
  dist (rep A k x) (onRows A f (rep A k x)) / √(k * D)

omit [C.Linear ℚ] in
theorem cost_nonneg (f : Mixer k D) : 0 ≤ cost A x f := by
  unfold cost; positivity

theorem cost_trans_le (f g : Mixer k D) :
    cost A x (f.trans g) ≤ cost A x f + cost A x g := by
  rw [add_comm, cost, cost, cost, ← add_div, onRows_trans]
  gcongr
  rw [← (via_onRows A g).dist_map _ (onRows A f _)]
  exact dist_triangle ..

theorem cost_conj_le (f g h : Mixer k D) (e : f.trans g = g.trans h) :
    cost A x h ≤ cost A x f + 2 * cost A x g := by
  have : cost A x h ≤ cost A x (g.trans h) + cost A x g := by
    rw [cost, cost, cost, ← add_div, onRows_trans]
    gcongr
    rw [dist_comm _ (onRows A g _), ← (via_onRows A h).dist_map (onRows A g _) _]
    exact dist_triangle ..
  rw [← e] at this
  linarith [cost_trans_le A x f g]

theorem cost_dil (f : Mixer k D) {t} (ht : 0 ≤ t) :
    cost A (dil t x) f = t * cost A x f := by
  have e : rep A k (dil t x) = dil t (rep A k x) :=
    (rows A k D).boxFlag_dil (fun _ => x) t
  rw [cost, cost, e, (via_onRows A f).map_dil, dist_dil ht, mul_div_assoc]

omit [C.Linear ℚ] in
theorem atCut_rep (k : ℕ) (t) : (rep A k x).atCut t = rowRepeat A k D (x.atCut t) :=
  (rows A k D).atCut_boxFlag _ t

theorem cost_copy (b : Gate D) :
    cost A x (copyGate b) = 0 := by
  let f := copyGate b
  have e : onRows A f (rep A D x) = rep A D x := by
    refine atCut_ext fun t => ?_
    rw [(via_onRows A f).cut]
    apply eq_of_len_eq
    · rw [rowMix_copy, atCut_rep]
      exact (row A D).total.map_mtrx_box_le (matrix b) (x.atCut_le t)
    · simpa only [one_mul] using (via_onRows A f).len_f ((rep A D x).atCut_le t)
  rw [cost,e,dist_self,zero_div]

def onRow (b : Gate D) (y : (row A D).total.Flag) : (row A D).total.Flag :=
  (A.mtrx (matrix b)).pushFlag _ y

theorem via_onRow (b : Gate D) :
    ViaEmbed 1 (A.mtrx (matrix b)).map (onRow A b) :=
  (A.iso_mtrx (matrix_unit b)).via (A.mtrx_on _)

theorem cost_local_sq (b : Fin k → Gate D) :
    cost A x (localGates b) ^ 2 =
      (𝔼 i, dist x (onRow A (b i) x) ^ 2) / D := by
  have e : onRows A (localGates b) (rep A k x) =
      (rows A k D).boxFlag (fun i => onRow A (b i) x) := by
    refine atCut_ext fun t => ?_
    erw [(via_onRows A (localGates b)).cut, rowMix_local, rep, Stack.atCut_boxFlag,
      Stack.map_diag_box _ _ (fun i => A.mtrx_on _), Stack.atCut_boxFlag]
    refine congrArg _ (funext fun i => ?_)
    exact ((via_onRow A (b i)).cut x t).symm
  erw [cost, e, rep, div_pow, Stack.dist_boxFlag_sq, sq_sqrt (by positivity),
    Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, div_div]
  rfl

theorem cost_repeat [NeZero k] (b : Gate D) :
    cost A x (localGates (fun _ : Fin k => b)) =
      cost A x (localGates (fun _ : Fin 1 => b)) := by
  apply (sq_eq_sq₀ (cost_nonneg ..) (cost_nonneg ..)).mp
  rw [cost_local_sq, cost_local_sq, Finset.expect_const Finset.univ_nonempty,
    Finset.expect_const Finset.univ_nonempty]

def signsMixer (a : Fin k → Fin D → ZMod 2) : Mixer k D :=
  localGates (signGate ∘ a)

theorem cost_signs (a : Fin k → Fin D → ZMod 2) :
    cost A x (signsMixer a) ^ 2 =
      (𝔼 i, (row A D).dispSign x (a i) ^ 2) / D := by
  rw [signsMixer, cost_local_sq]
  simp only [onRow, Function.comp_apply, mtrx_signGate]
  rfl

omit [C.Linear ℚ] in
theorem distSq_atCut {p : ℕ} {Y : C.Ob} {y z : Y.Flag}
    (hy : (grid p).Supports y) (hz : (grid p).Supports z) :
    distSq (mesh p)
      (fun i : Fin (grid p).n => y.atCut (grid p i.succ))
      (fun i => z.atCut (grid p i.succ)) = dist y z ^ 2 := by
  rw [← distSq_sample (grid_jump _) hy hz]
  unfold distSq
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rfl

theorem catDispl_cost (r : Request) {x : (row A r.D).total.Flag}
    (h : (grid r.p).Supports x) (f : Mixer k r.D) :
    catDispl r A (fun i => x.atCut (grid r.p i.succ)) k f = cost A x f := by
  have h₁ : (grid r.p).Supports (rep A k x) := by
    intro s t e
    have l : x.atCut s = x.atCut t := congrArg Subtype.val (h e)
    apply Subtype.ext
    change (rep ..).atCut s = (rep ..).atCut t
    rw [atCut_rep, atCut_rep,l]
  have h₂ : (grid r.p).Supports (onRows A f (rep A k x)) := by
    intro s t e
    have l : (rep A k x).atCut s = (rep A k x).atCut t := congrArg Subtype.val (h₁ e)
    apply Subtype.ext
    change (onRows ..).atCut s = (onRows ..).atCut t
    rw [(via_onRows A f).cut, (via_onRows A f).cut,l]
  have q := distSq_atCut h₁ h₂
  simp only [(via_onRows A f).cut, atCut_rep] at q
  refine Eq.trans (congrArg (fun t : ℝ => √(t / (k * r.D))) q) ?_
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq dist_nonneg]
  rfl

theorem response {D₀} (sep : CatSep D₀ C) (r : Request) (big : D₀ r.p ≤ r.D) :
    ∃ (A : C.Ob) (x : (row A r.D).total.Flag),
      A.rk = 1 ∧ Simple x ∧ InCap (-0.5) 0.5 x ∧
      0.00025 ≤ cost A x (transpose r.D) ∧
      ∀ i, cost A x (r.tests i).g ≤ (2 * eps r.p + fee r.D (r.tests i).k) / 40 := by
  obtain ⟨A,U,h⟩ := sep r big
  let V (i : Fin (grid r.p).n) : Set.Iic (row A r.D).total.full := ⟨U i,h.onRow i⟩
  have v : Antitone V := fun _ _ e => h.anti e
  let x : (row A r.D).total.Flag := (grid r.p).flag V
  have hx : (grid r.p).Supports x := (grid r.p).supports_flag _
  have uv : (fun i : r.ix => x.atCut (grid r.p i.succ)) = U := funext fun i =>
    congrArg Subtype.val (show cut x (grid r.p i.succ) = V i from (grid r.p).cut_flag v i)
  have t : (0 : ℝ) ≤ 1/40 := by norm_num
  refine ⟨A, dil (1/40) x, h.one, hx.simple.dil _, ?_, ?_, fun i => ?_⟩
  · convert hx.cap.dil t using 1 <;> norm_num [grid_lo, grid_hi]
  · rw [cost_dil _ _ _ t, ← catDispl_cost _ r hx, uv]
    linarith [h.lower]
  · rw [cost_dil _ _ _ t, ← catDispl_cost _ r hx, uv]
    linarith [h.upper i]

end Conjectures.Bsd.SeedC05.Permutations

end P14Mixing

section P14Walsh

namespace Conjectures.Bsd.SeedC05.Permutations
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC10C13b
open scoped BigOperators
open Real PermCharge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC02.Sep Sheet

variable {D m : ℕ}

structure Words (D : ℕ) where
  m : ℕ
  equiv : Fin D ≃ (Fin m → ZMod 2)

namespace Words

theorem exists_of_pow (h : D = 2^m) : Nonempty (Words D) :=
  ⟨⟨m, Fintype.equivOfCardEq (by simp [h, ZMod.card])⟩⟩

variable (w : Words D)

def plus (i j : Fin D) : Fin D := w.equiv.symm (w.equiv i + w.equiv j)

theorem plus_comm (i j) : w.plus i j = w.plus j i := by rw [plus, plus, add_comm]

theorem plus_cancel (i j) : w.plus i (w.plus i j) = j := by
  apply w.equiv.injective
  simp only [plus, Equiv.apply_symm_apply]
  ext t
  exact (show ∀ a b : ZMod 2, a + (a + b) = b by decide) (w.equiv i t) (w.equiv j t)

def bit (i j : Fin D) : ZMod 2 := ∑ t, w.equiv i t * w.equiv j t

def H (i j : Fin D) : ℚ := phase (w.bit i j)

theorem H_comm (i j) : w.H i j = w.H j i := by
  simp only [H, bit, mul_comm]

theorem H_self (i j) : w.H i j * w.H i j = 1 := by
  rw [H, phase]; split <;> simp

theorem H_plus (i j k) : w.H (w.plus i j) k = w.H i k * w.H j k := by
  have p (a b : ZMod 2) : phase (a+b) = phase a * phase b := by
    rcases eq_zero_or_one a with rfl|rfl <;> rcases eq_zero_or_one b with rfl|rfl <;>
      simp [phase, show (1 : ZMod 2) + 1 = 0 by decide]
  simp only [H, bit, plus, Equiv.apply_symm_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, p]

theorem orth (i j) :
    ∑ k, w.H k i * w.H k j = if i = j then (D : ℚ) else 0 := by
  by_cases e : i = j
  · subst j; simp [w.H_self]
  have ne : w.equiv i ≠ w.equiv j := w.equiv.injective.ne e
  obtain ⟨t, ht⟩ := Function.ne_iff.mp ne
  let v := w.equiv.symm (Pi.single t 1)
  have s (x) : w.H v x = phase (w.equiv x t) := by simp [H,bit,v,Pi.single_apply]
  have st : w.H v i * w.H v j = -1 := by
    rw [s,s]
    rcases eq_zero_or_one (w.equiv i t) with a|a <;>
      rcases eq_zero_or_one (w.equiv j t) with b|b <;> simp [a,b,phase] at ht ⊢
  rw [ite_eq_right e, ← neg_eq_self, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Function.Involutive.toPerm (w.plus v) (w.plus_cancel v)) _ _ fun k => ?_
  change _ = w.H (w.plus v k) i * w.H (w.plus v k) j
  rw [H_plus, H_plus, mul_mul_mul_comm, st, neg_one_mul]

def walshMap : (Fin D → ℚ) →ₗ[ℚ] (Fin D → ℚ) where
  toFun f i := ∑ j, w.H i j * f j
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem walshMap_inj : Function.Injective w.walshMap := by
  have e (f : Fin D → ℚ) (i) :
      ∑ k, w.H k i * w.walshMap f k = D * f i := by
    change (∑ k, w.H k i * ∑ j, w.H k j * f j) = _
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, w.orth]
  intro f g h
  funext i
  have : 0 < D := i.pos
  apply mul_left_cancel₀ (show (D : ℚ) ≠ 0 by positivity)
  rw [← e, ← e, h]

def walsh : Gate D :=
  LinearEquiv.ofBijective w.walshMap
    ⟨w.walshMap_inj, LinearMap.injective_iff_surjective.mp w.walshMap_inj⟩

def diagonal : Mixer D D := signsMixer w.bit

def rowH : Mixer D D := localGates fun _ => w.walsh
def copyH : Mixer D D := copyGate w.walsh

def rowAdd : Mixer D D where
  toFun v := fun (i,j) => v (i, w.plus i j)
  invFun v := fun (i,j) => v (i, w.plus i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun (i,j) => congrArg (fun k => v (i,k)) (w.plus_cancel i j)
  right_inv v := funext fun (i,j) => congrArg (fun k => v (i,k)) (w.plus_cancel i j)

def copyAdd : Mixer D D := (transpose D).trans (w.rowAdd.trans (transpose D))

theorem swap :
    w.copyAdd.trans (w.rowAdd.trans w.copyAdd) = transpose D := by
  refine LinearEquiv.ext fun f => funext fun (i,j) => ?_
  change f (w.plus (w.plus (w.plus j i) j) (w.plus j i),
    w.plus (w.plus j i) j) = f (j,i)
  rw [plus_comm _ _ j, plus_cancel, plus_comm _ j i, plus_cancel]

theorem row_conj : w.diagonal.trans w.rowH = w.rowH.trans w.rowAdd := by
  refine LinearEquiv.ext fun f => funext fun (i,j) => ?_
  change (∑ t, w.H j t * (w.H i t * f (i,t))) =
    ∑ t, w.H (w.plus i j) t * f (i,t)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [H_plus]
  ring

theorem copy_conj : w.diagonal.trans w.copyH = w.copyH.trans w.copyAdd := by
  refine LinearEquiv.ext fun f => funext fun (i,j) => ?_
  change (∑ t, w.H i t * (w.H t j * f (t,j))) =
    ∑ t, w.H (w.plus j i) t * f (t,j)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [H_plus, H_comm _ t j]
  ring

variable [NeZero D]

def test : Test D where
  k := 1
  le := NeZero.pos D
  g := localGates fun _ => w.walsh

variable {C : Sheet} [C.Linear ℚ] [C.Length] [C.Complete] (A : C.Ob)
variable (x : (row A D).total.Flag)

theorem cost_swap :
    cost A x (transpose D) ≤ 3 * cost A x w.diagonal + 2 * cost A x w.test.g := by
  rw [← w.swap]
  apply (cost_trans_le ..).trans
  apply (add_le_add le_rfl (cost_trans_le ..)).trans
  have e : cost A x w.rowH = cost A x w.test.g := cost_repeat ..
  have z : cost A x w.copyH = 0 := cost_copy ..
  linarith [cost_conj_le A x _ _ _ w.copy_conj, cost_conj_le A x _ _ _ w.row_conj]

theorem large_sign {n : ℕ} (hn : 1000 ≤ n)
    (lo : 0.00025 ≤ cost A x (transpose D))
    (hi : cost A x w.test.g ≤ (2 * eps n + fee D w.test.k) / 40) :
    ∃ a, 0.00005 ^ 2 * D ≤ (row A D).dispSign x a ^ 2 := by
  have fee0 : fee D w.test.k = 0 := by simp [fee, test]
  have en : eps n ≤ 0.001 := by
    rw [eps, div_le_iff₀ (by positivity)]
    linarith [show (1000 : ℝ) ≤ n by exact_mod_cast hn]
  have dl : 0.00005 ≤ cost A x w.diagonal := by linarith [w.cost_swap A x]
  have dl' := pow_le_pow_left₀ (by norm_num) dl 2
  have pd : 0 < (D : ℝ) := by exact_mod_cast NeZero.pos D
  rw [diagonal, cost_signs, le_div_iff₀ pd] at dl'
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => (row A D).dispSign x (w.bit j) ^ 2) Finset.univ_nonempty
  refine ⟨w.bit i, dl'.trans ?_⟩
  exact (Finset.expect_le_expect hi).trans (Finset.expect_const Finset.univ_nonempty _).le

end Words

variable {I : Type} [Fintype I] [Nonempty I]

def tests (a : I → Fin D → ZMod 2) (h : Fintype.card I ≤ D) : Test D where
  k := Fintype.card I
  le := h
  g := signsMixer (a ∘ (Fintype.equivFin I).symm)

def rateSq (D n k : ℕ) := eps n + log k / log D

theorem fee_sq {D k : ℕ} (d : 1 ≤ D) (p : 1 ≤ k) (n : ℕ) :
    ((2 * eps n + fee D k) / 40)^2 ≤ rateSq D n k := by
  have r : 0 ≤ log k / log D := div_nonneg
    (log_nonneg (by exact_mod_cast p)) (log_nonneg (by exact_mod_cast d))
  unfold fee rateSq
  nlinarith [sq_sqrt r, eps_pos n, eps_le_one n,
    sq_nonneg (eps n - √(log k / log D))]

variable {C : Sheet} [C.Linear ℚ] [C.Length] [C.Complete]

def Controls (n : ℕ) (A : C.Ob) (x : (row A D).total.Flag) (a : I → Fin D → ZMod 2) : Prop :=
  (𝔼 i, (row A D).dispSign x (a i) ^ 2) ≤ rateSq D n (Fintype.card I) * D

theorem controls {n} (A : C.Ob) (x : (row A D).total.Flag) (a : I → Fin D → ZMod 2)
    (h : Fintype.card I ≤ D)
    (u : cost A x (tests a h).g ≤ (2 * eps n + fee D (tests a h).k) / 40) :
    Controls n A x a := by
  have i : 1 ≤ Fintype.card I := Fintype.card_pos
  have d : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D from i.trans h)
  have q := (pow_le_pow_left₀ (cost_nonneg ..) u 2).trans (fee_sq (i.trans h) i n)

  simp only [tests] at q
  rw [cost_signs, div_le_iff₀ d] at q
  refine le_trans ?_ q
  exact (Fintype.expect_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl)).ge

theorem three {D₀} (sep : CatSep D₀ C)
    {n} (hn : 1000 ≤ n) (big : D₀ n ≤ D) (d : 2 ≤ D) (pow : D = 2^m)
    {J : Type} [Fintype J] [Nonempty J]
    (p : I → Fin D → ZMod 2) (q : J → Fin D → ZMod 2)
    (i : Fintype.card I ≤ D) (j : Fintype.card J ≤ D) :
    ∃ (A : C.Ob) (x : (row A D).total.Flag),
      A.rk = 1 ∧ Simple x ∧ InCap (-0.5) 0.5 x ∧
      Controls n A x p ∧ Controls n A x q ∧
      ∃ a, 0.00005 ^ 2 * D ≤ (row A D).dispSign x a ^ 2 := by
  obtain ⟨w⟩ := Words.exists_of_pow pow
  let : NeZero D := ⟨by omega⟩
  let r : Request := ⟨n, D, d, ![w.test, tests p i, tests q j]⟩
  obtain ⟨A, x, one, simple, cap, lo, hi⟩ := response sep r big
  exact ⟨A, x, one, simple, cap, controls A x p i (hi 1), controls A x q j (hi 2),
    w.large_sign A x hn lo (hi 0)⟩

end Conjectures.Bsd.SeedC05.Permutations

end P14Walsh

end

/-
Adapted from OpenAI, openai/math, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory
BSD/RADCOM/C02/SepGrid.lean
BSD/RADCOM/Cat/Stack/Mtrx.lean
BSD/RADCOM/C05/Perm/Mixing.lean
BSD/RADCOM/C05/Perm/Walsh.lean
This version uses the verified BSD definitions and replaces project operators and tactics
with explicit terms and proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
