import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Entropy
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Registers

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.EN.Caps -/
noncomputable section FromHWENCaps

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT AR
open scoped unitInterval

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

lemma ray_anti (d : ℝ → ℝ) (h : ∀ t, 0 ≤ t → d t ≤ (d 0 + d (2 * t)) / 2)
    (b : ℝ) (hb : ∀ t, 0 ≤ t → d t ≤ b) {t : ℝ} (ht : 0 ≤ t) : d t ≤ d 0 := by
  let S := d '' Set.Ici 0
  have hd : BddAbove S := ⟨b, by rintro _ ⟨t, ht, rfl⟩; exact hb t ht⟩
  have ub {t} (ht : 0 ≤ t) : d t ≤ sSup S := le_csSup hd ⟨t, ht, rfl⟩
  apply (ub ht).trans
  have : sSup S ≤ (d 0 + sSup S) / 2 := by
    refine csSup_le ⟨_, 0, Set.self_mem_Ici, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have := ub (t := 2 * u) (mul_nonneg (by norm_num) hu)
    linarith [h u hu]
  linarith

variable {x : G A} {y : G B} {f : Value A B} {t u : ℝ}

lemma disp_heat (x : G A) (f : Value A B) (y : G B) (ht : 0 ≤ t) :
    disp (shift x t) f y ≤ disp x f y := by
  nth_rw 2 [← shift_zero x]
  apply ray_anti (fun t => disp (shift x t) f y) _ (2 * (size x + size y)) _ ht
  · intro u _
    have h := disp_chord (shift x 0) f y (shift x (2 * u)) y halfTime
    rw [chord_shift, chord_same, chord_same, coe_halfTime,
      show (1 - 1 / 2) * 0 + 1 / 2 * (2 * u) = u from by ring] at h
    linarith
  · intro u hu
    apply (disp_le _ _ _ (anchor u) (anchor 0)).trans
    rw [(emit_anchor f hu).disp, zero_add, anchor_zero, anchor, dist_shift]
    exact le_refl _

lemma disp_shift_le (x : G A) (f : Value A B) (y : G B) (h : u ≤ t) :
    disp (shift x t) f (shift y u) ≤ disp x f y := by
  rw [← sub_add_cancel t u, shift_add, disp_shift]
  exact disp_heat _ _ _ (sub_nonneg.mpr h)

lemma Emit.shift_of_le (e : Emit x f y) (h : u ≤ t) :
    Emit (AR.shift x t) f (AR.shift y u) :=
  (disp_nonpos ..).mp ((disp_shift_le _ _ _ h).trans e.disp.le)

lemma lower_anchor (h : u ≤ t) : Lower (anch G A t) u :=
  emit_anchor _ h

@[simp] lemma lower_anchor_self (t : ℝ) : Lower (anch G A t) t :=
  lower_anchor le_rfl

@[simp] lemma lower_zero : Lower (0 : G A) 0 := by
  simpa using lower_anchor_self (G := G) (A := A) 0

lemma isClosed_lower : IsClosed {x : G A | Lower x t} :=
  (isClosed_emit (Value.id A)).preimage (f := fun x => (x, anchor t)) (by fun_prop)

namespace Lower
variable (h : Lower x t)
include h

lemma arrow : Emit x (Value.id _) (anchor t) := h

lemma mono (e : u ≤ t) : Lower x u :=
  h.arrow.trans (emit_anchor _ e)

lemma tensor (h' : Lower y t) : Lower ((tensor x y)) t := by
  rw [Lower, ← tensor_anchor]
  exact h.arrow.prod h'.arrow

lemma shift (r : ℝ) : Lower (shift x r) (t + r) := by
  rw [Lower, ← shift_anchor]; exact h.arrow.shift r

lemma interpolate {x' : G A} (h' : Lower x' u) (r : I) :
    Lower (chord x x' r) ((1 - (r : ℝ)) * t + r * u) := by
  rw [Lower, ← chord_anchor]; exact h.arrow.chord h'.arrow r

lemma chord {x' : G A} (h' : Lower x' t) (r : I) :
    Lower (chord x x' r) t := by
  simpa only [show (1 - (r : ℝ)) * t + r * t = t from by ring] using h.interpolate h' r

lemma halfChord {x' : G A} (h' : Lower x' t) : Lower (halfChord x x') t :=
  h.chord h' _

lemma dil [Conical G] {r : ℝ} (hr : 0 ≤ r) : Lower (dil r x) (r * t) := by
  rw [Lower, ← dil_anchor hr]; exact h.arrow.dil r

end Lower

lemma upper_anchor (h : t ≤ u) : Upper (anch G A t) u :=
  emit_anchor _ h

@[simp] lemma upper_anchor_self (t : ℝ) : Upper (anch G A t) t :=
  upper_anchor le_rfl

@[simp] lemma upper_zero : Upper (0 : G A) 0 := by
  simpa using upper_anchor_self (G := G) (A := A) 0

lemma isClosed_upper : IsClosed {x : G A | Upper x t} :=
  (isClosed_emit (Value.id A)).preimage (f := fun x => (anchor t, x)) (by fun_prop)

namespace Upper
variable (h : Upper x t)
include h

lemma arrow : Emit (anchor t) (Value.id _) x := h

lemma mono (e : t ≤ u) : Upper x u :=
  (emit_anchor _ e).trans h

lemma tensor (h' : Upper y t) : Upper ((tensor x y)) t := by
  rw [Upper, ← tensor_anchor]
  exact h.arrow.prod h'.arrow

lemma shift (r : ℝ) : Upper (shift x r) (t + r) := by
  rw [Upper, ← shift_anchor]; exact h.arrow.shift r

lemma interpolate {x' : G A} (h' : Upper x' u) (r : I) :
    Upper (chord x x' r) ((1 - (r : ℝ)) * t + r * u) := by
  rw [Upper, ← chord_anchor]; exact h.arrow.chord h'.arrow r

lemma chord {x' : G A} (h' : Upper x' t) (r : I) :
    Upper (chord x x' r) t := by
  simpa only [show (1 - (r : ℝ)) * t + r * t = t from by ring] using h.interpolate h' r

lemma halfChord {x' : G A} (h' : Upper x' t) : Upper (halfChord x x') t :=
  h.chord h' _

lemma dil [Conical G] {r : ℝ} (hr : 0 ≤ r) : Upper (dil r x) (r * t) := by
  rw [Upper, ← dil_anchor hr]; exact h.arrow.dil r

end Upper

lemma Upper.emit (h : Upper y t) (f : Value A B) : Emit (anchor t) f y :=
  (emit_anchor f le_rfl).trans h

lemma Gate.pad_of_ctrl
    (ctrl : ∀ q : ∀ i, A i → (B i ≃ B i),
      (Gate.ctrl q).act ((tensor x (anchor t))) = (tensor x (anchor t)))
    (p : Gate ((Reg.prod A B)) ((Reg.prod C D))) (g : Gate A C)
    (hp : ∀ i a, (p i a).1 = g i a.1) :
    p.act ((tensor x (anchor t))) = (tensor (g.act x) (anchor t)) := by
  have hi (i) (b) : ((p i).symm b).1 = (g i).symm b.1 := by
    apply (g i).injective
    rw [← hp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let r (i) (a : A i) : B i ≃ D i := {
    toFun := fun b => (p i (a, b)).2
    invFun := fun d => ((p i).symm (g i a, d)).2
    left_inv b := by
      have e : (g i a, (p i (a, b)).2) = p i (a, b) := Prod.ext (hp i (a, b)).symm rfl
      dsimp; rw [e, Equiv.symm_apply_apply]
    right_inv d := by
      have e : (a, ((p i).symm (g i a, d)).2) = (p i).symm (g i a, d) :=
        Prod.ext (by simp [hi]) rfl
      dsimp; rw [e, Equiv.apply_symm_apply]
  }
  let h : Gate B D := fun i => r i 0
  let q (i) (a) := (r i a).trans (h i).symm
  have e : p = (Gate.ctrl q).trans (g.prod h) := by
    apply Gate.ext; intro i z
    change p i z = (g i _, h i ((h i).symm _))
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (hp ..) rfl
  rw [e, Gate.act_trans, ctrl, Gate.act_prod, Gate.act_anchor]

variable [EA G]

lemma Emit.ctrl (h : Emit x f (anch G B t)) (p : ∀ i, B i → (C i ≃ C i)) :
    (Gate.ctrl (fun i a => p i (f i a))).act ((tensor x (anchor t))) = (tensor x (anchor t)) := by
  have e := EA.bound x f p t
  rw [h.disp, mul_zero] at e
  exact (Gate.disp_eq_zero ..).mp (e.antisymm (Gate.disp_nonneg ..))

lemma Emit.map_val (h : Emit x f (anch G B t)) (g : Value B C) :
    Emit x ((Value.comp g f)) (anchor t) :=
  h.ctrl (fun i b => Equiv.addRight (g i b))

namespace Lower
variable (h : Lower x t)
include h

lemma ctrl (p : ∀ i, A i → (C i ≃ C i)) :
    (Gate.ctrl p).act ((Ent.tensor x (anchor t))) = (Ent.tensor x (anchor t)) :=
  h.arrow.ctrl p

lemma emit_anchor (f : Value A B) : Emit x f (anchor t) :=
  h.arrow.map_val f

lemma emit (f : Value A B) (h' : Upper y t) : Emit x f y :=
  (h.emit_anchor f).trans h'

lemma act (p : Gate A B) : Lower (p.act x) t :=
  (emit_act_iff ..).mpr (h.emit_anchor _)

lemma pad_act (g : Gate A D)
    (p : Gate ((Reg.prod A B)) ((Reg.prod D C))) (hp : ∀ i a, (p i a).1 = g i a.1) :
    p.act ((Ent.tensor x (anchor t))) = (Ent.tensor (g.act x) (anchor t)) :=
  p.pad_of_ctrl h.ctrl g hp

lemma pad (p : Gate ((Reg.prod A B)) ((Reg.prod A C))) (hp : ∀ i a, (p i a).1 = a.1) :
    p.act ((Ent.tensor x (anchor t))) = (Ent.tensor x (anchor t)) := by
  rw [h.pad_act (.refl _) p hp, Gate.act_refl]

end Lower

@[simp] lemma lower_act_iff (p : Gate A B) : Lower (p.act x) t ↔ Lower x t :=
  ⟨fun h => p.symm_act_act x ▸ h.act p.symm, fun h => h.act _⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENCaps

/- HW.EN.Split -/
noncomputable section FromHWENSplit

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

def projected (x : G ((Reg.prod A B))) : G ((Reg.prod A B)) := (tensor ((split x).1) ((split x).2))

abbrev splitSet (G : Geo s) (A B : Reg s) : Set (G ((Reg.prod A B))) :=
  Set.range (Function.uncurry tensor)

lemma tensor_mem (a : G A) (b : G B) : (tensor a b) ∈ splitSet G A B := ⟨(a, b), rfl⟩

lemma geoconvex_splitSet : Geoconvex (splitSet G A B) := by
  rintro _ ⟨⟨x, y⟩, rfl⟩ _ ⟨⟨z, w⟩, rfl⟩ r
  change chord ((tensor x y)) ((tensor z w)) r ∈ _
  rw [chord_tensor]
  exact tensor_mem _ _

lemma projects_split (x : G ((Reg.prod A B))) :
    Projects (splitSet G A B) x (projected x) := by
  have h := geoconvex_splitSet.projects
    closedEmbedding_tensor.isClosed_range.isComplete ⟨_, tensor_mem 0 0⟩ x
  obtain ⟨⟨a, b⟩, e⟩ := h.mem
  rw [← e] at h
  change Projects _ x ((tensor a b)) at h
  have m : ∀ a b, dist x ((tensor ((split x).1) ((split x).2))) ≤ dist x ((tensor a b)) := by
    unfold split
    exact Classical.epsilon_spec (p := fun p : G A × G B =>
        ∀ c d, dist x ((tensor p.1 p.2)) ≤ dist x ((tensor c d)))
      ⟨(a, b), fun c d => h.dist_le (tensor_mem c d)⟩
  have : projected x = (tensor a b) := h.unique (tensor_mem _ _) (m a b)
  rwa [this]

lemma split_variance (x : G ((Reg.prod A B))) (a : G A) (b : G B) :
    dist x (projected x) ^ 2 + dist (projected x) ((tensor a b)) ^ 2 ≤
      dist x ((tensor a b)) ^ 2 :=
  (projects_split x).sq_le (tensor_mem a b)

lemma projected_min (x : G ((Reg.prod A B))) (a : G A) (b : G B) :
    dist x (projected x) ≤ dist x ((tensor a b)) :=
  (projects_split x).dist_le (tensor_mem a b)

lemma split_eq {x : G ((Reg.prod A B))} {a : G A} {b : G B}
    (h : ∀ c d, dist x ((tensor a b)) ≤ dist x ((tensor c d))) :
    split x = (a, b) :=
  closedEmbedding_tensor.injective
    ((projects_split x).unique (tensor_mem a b) (h _ _)).symm

@[simp] lemma split_tensor (a : G A) (b : G B) :
    split ((tensor a b)) = (a, b) :=
  split_eq (fun _ _ => by rw [dist_self]; exact dist_nonneg)

@[simp] lemma projected_tensor (a : G A) (b : G B) :
    projected ((tensor a b)) = (tensor a b) := by simp [projected]

@[simp] lemma split_anchor (t : ℝ) :
    split (anch G ((Reg.prod A B)) t) = (anchor t, anchor t) := by
  rw [anch, ← tensor_anchor, split_tensor]

@[simp] lemma split_zero : split (0 : G ((Reg.prod A B))) = (0, 0) := by
  rw [← tensor_zero, split_tensor]

@[simp] lemma split_projected (x : G ((Reg.prod A B))) : split (projected x) = split x := by
  simp [projected]

lemma dist_projected (x y : G ((Reg.prod A B))) :
    dist (projected x) (projected y) ≤ dist x y :=
  (projects_split x).contract (projects_split y)

lemma dist_sq_split (x y : G ((Reg.prod A B))) :
    dist (split x).1 (split y).1 ^ 2 + dist (split x).2 (split y).2 ^ 2 ≤ dist x y ^ 2 := by
  rw [← dist_sq_tensor]
  exact pow_le_pow_left₀ dist_nonneg (dist_projected x y) _

lemma dist_split_fst (x y : G ((Reg.prod A B))) :
    dist (split x).1 (split y).1 ≤ dist x y :=
  (dist_left_le ..).trans (dist_projected x y)

lemma dist_split_snd (x y : G ((Reg.prod A B))) :
    dist (split x).2 (split y).2 ≤ dist x y :=
  (dist_right_le ..).trans (dist_projected x y)

lemma dist_split (x y : G ((Reg.prod A B))) : dist (split x) (split y) ≤ dist x y :=
  max_le (dist_split_fst ..) (dist_split_snd ..)

lemma lipschitz_split : LipschitzWith 1 (split : G ((Reg.prod A B)) → _) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_split x y

lemma continuous_split : Continuous (split : G ((Reg.prod A B)) → _) :=
  lipschitz_split.continuous

lemma continuous_projected : Continuous (projected : G ((Reg.prod A B)) → _) := by
  exact continuous_tensor_comp continuous_split.fst continuous_split.snd

lemma split_shift (x : G ((Reg.prod A B))) (t : ℝ) :
    split (shift x t) = (shift (split x).1 t, shift (split x).2 t) := by
  apply split_eq
  intro c d
  rw [← shift_tensor, dist_shift, dist_shift_left, shift_tensor]
  exact projected_min ..

lemma split_act_prod (g : Gate A C) (h : Gate B D) (x : G ((Reg.prod A B))) :
    split ((g.prod h).act x) = (g.act (split x).1, h.act (split x).2) := by
  apply split_eq
  intro c d
  rw [← Gate.act_prod, Gate.dist_act, Gate.dist_act_eq, Gate.symm_prod, Gate.act_prod]
  exact projected_min ..

lemma projected_act_prod (g : Gate A C) (h : Gate B D) (x : G ((Reg.prod A B))) :
    projected ((g.prod h).act x) = (g.prod h).act (projected x) := by
  simp [projected, split_act_prod]

lemma split_swap (x : G ((Reg.prod A B))) :
    split ((Gate.swap _ _).act x) = ((split x).2, (split x).1) := by
  apply split_eq
  intro c d
  rw [← Gate.act_swap (split x).1, Gate.dist_act, Gate.dist_act_eq,
    Gate.symm_swap, Gate.act_swap]
  exact projected_min ..

lemma size_variance_projected (x : G ((Reg.prod A B))) :
    dist x (projected x) ^ 2 + size (projected x) ^ 2 ≤ size x ^ 2 := by
  simpa [size] using split_variance x 0 0

lemma size_projected_le (x : G ((Reg.prod A B))) : size (projected x) ≤ size x := by
  simpa [size, projected] using dist_projected x 0

@[simp] lemma len_projected (x : G ((Reg.prod A B))) : len (projected x) = len x := by
  symm
  apply sub_eq_zero.mp (slope_zero (b :=
    (size x ^ 2 - size (projected x) ^ 2 - dist x (projected x) ^ 2) / 2) ?_)
  intro t
  have h := split_variance x (anchor t) (anchor t)
  rw [tensor_anchor, anchor, dist_sq_shift_right, dist_sq_shift_right] at h
  unfold size; linarith

lemma len_split (x : G ((Reg.prod A B))) :
    len (split x).1 + len (split x).2 = len x := by
  rw [← len_tensor]; exact len_projected x

section
variable [Conical G]

lemma split_dil (x : G ((Reg.prod A B))) (t : ℝ) :
    split (dil t x) = (dil t (split x).1, dil t (split x).2) := by
  rcases le_or_gt t 0 with h | h
  · simp [dil_nonpos h]
  apply split_eq
  intro c d
  rw [← dil_inv_dil h c, ← dil_inv_dil h d, ← dil_tensor, ← dil_tensor,
    dist_dil h.le, dist_dil h.le]
  exact mul_le_mul_of_nonneg_left (projected_min ..) h.le

lemma pair_projected (x : G ((Reg.prod A B))) (a : G A) (b : G B) :
    pair x ((tensor a b)) ≤ pair (projected x) ((tensor a b)) := by
  by_contra! h
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 ≤ t ∧
      size x ^ 2 < 2 * t * (pair x ((tensor a b)) - pair (projected x) ((tensor a b))) := by
    let k := pair x ((tensor a b)) - pair (projected x) ((tensor a b))
    have hk : 0 < k := sub_pos.mpr h
    obtain ⟨t, ht⟩ := exists_gt (size x ^ 2 / k)
    exact ⟨t, le_trans (by positivity) ht.le, by nlinarith [(div_lt_iff₀ hk).mp ht]⟩
  have e := split_variance x (dil t a) (dil t b)
  rw [← dil_tensor] at e
  rw [mul_assoc, mul_sub, ← pair_dil_right ht, ← pair_dil_right ht] at ht'
  unfold pair at ht'
  nlinarith

lemma size_variance_projected_eq (x : G ((Reg.prod A B))) :
    dist x (projected x) ^ 2 + size (projected x) ^ 2 = size x ^ 2 := by
  refine (size_variance_projected x).antisymm ?_
  have h : pair x (projected x) ≤ pair (projected x) (projected x) := pair_projected x ..
  rw [pair, pair, dist_self] at h
  linarith

end

def InterSplit (x : G ((Reg.prod A B))) (y : G ((Reg.prod C D))) : Prop :=
  split ((Gate.inter _ _ _ _).act ((tensor x y))) =
    ((tensor ((split x).1) ((split y).1)), (tensor ((split x).2) ((split y).2)))

export GroupLaw (split_prod)
export ProjLaw (spectator)

lemma interSplit [GroupLaw G] (x : G ((Reg.prod A B))) (y : G ((Reg.prod C D))) : InterSplit x y :=
  split_prod ..

lemma GroupLaw.mk' (h : ∀ {A B C D} (x : G ((Reg.prod A B))) (y : G ((Reg.prod C D))), InterSplit x y) :
    GroupLaw G where
  split_prod := h
  spectator {A B C} x z := by
    let t := Reg.unit s
    have h0 := h x ((tensor (0 : G t) z))
    unfold InterSplit at h0
    have e : Gate.assoc A B C =
        (((Gate.refl _).prod ((Gate.runit C).symm.trans (.swap C t))).trans
          (.inter _ _ _ _)).trans ((Gate.runit A).prod (.refl _)) := rfl
    rw [e, Gate.act_trans, split_act_prod, Gate.act_trans, Gate.act_prod, Gate.act_refl,
      Gate.act_trans, Gate.act_runit_symm, Gate.act_swap, h0, split_tensor]
    simp

lemma InterSplit.symm {x : G ((Reg.prod A B))} {y : G ((Reg.prod C D))} (h : InterSplit x y) :
    InterSplit y x := by
  have e : Gate.inter C D A B =
      ((Gate.swap _ _).trans (.inter _ _ _ _)).trans ((Gate.swap _ _).prod (.swap _ _)) :=
    rfl
  unfold InterSplit at *
  rw [e, Gate.act_trans, split_act_prod, Gate.act_trans, Gate.act_swap, h]
  simp

lemma split_last [ProjLaw G] (x : G ((Reg.prod A B))) (z : G C) :
    split ((Gate.last _ _ _).act ((tensor x z))) = ((tensor ((split x).1) z), (split x).2) := by
  have e : Gate.last A B C =
      (((Gate.swap _ _).prod (.refl _)).trans (.assoc _ _ _)).trans (.swap _ _) := rfl
  rw [e, Gate.act_trans, Gate.act_trans, Gate.act_prod, Gate.act_refl,
    split_swap, spectator, split_swap]

lemma interSplit_right [ProjLaw G] (x : G ((Reg.prod A B))) (y : G C) (z : G D) :
    InterSplit x ((tensor y z)) := by
  have e : Gate.inter A B C D =
      ((Gate.assoc _ _ _).symm.trans ((Gate.last _ _ _).prod (.refl _))).trans (.assoc _ _ _) :=
    rfl
  rw [InterSplit, e, Gate.act_trans, Gate.act_trans, Gate.act_assoc_symm, Gate.act_prod,
    Gate.act_refl, spectator, split_last, split_tensor]

lemma interSplit_anchor [ProjLaw G] (x : G ((Reg.prod A B))) (t : ℝ) :
    InterSplit x (anch G ((Reg.prod C D)) t) := by
  rw [anch, ← tensor_anchor]; exact interSplit_right ..

lemma disp_sq_split (x : G ((Reg.prod A B))) (f : Value A C) (g : Value B D) (y : G ((Reg.prod C D)))
    (sp : InterSplit x y) :
    disp (split x).1 f (split y).1 ^ 2 + disp (split x).2 g (split y).2 ^ 2 ≤
      disp x (f.prod g) y ^ 2 := by
  let p := Gate.inter A B C D
  let q := (Gate.shear f).prod (Gate.shear g)
  have h := dist_sq_split (p.act ((tensor x y))) (q.act (p.act ((tensor x y))))
  have e : q.act (p.act ((tensor x y))) = p.act ((Gate.shear (f.prod g)).act ((tensor x y))) := by
    rw [← Gate.act_trans, ← Gate.act_trans]
    rfl
  rw [split_act_prod, sp, e, p.dist_act] at h
  exact h

lemma disp_split_prod_fst (x : G ((Reg.prod A B))) (f : Value A C) (g : Value B D) (y : G ((Reg.prod C D)))
    (sp : InterSplit x y) :
    disp (split x).1 f (split y).1 ≤ disp x (f.prod g) y := by
  apply le_of_sq_le_sq _ (disp_nonneg ..)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (disp_sq_split x f g y sp)

lemma disp_split_fst [ProjLaw G] (x : G ((Reg.prod A B))) (f : Value A C) (y : G C) :
    disp (split x).1 f y ≤ disp x ((Value.comp f (Value.fst _ _))) y := by
  let g : Value B C := 0
  have h := disp_split_prod_fst x f g ((tensor y y)) (interSplit_right ..)
  rw [split_tensor, show f.prod g =
    (Value.comp (Value.inl _ _) (Value.comp f (Value.fst _ _))) from rfl, disp_inl] at h
  exact h

lemma disp_split_target_fst [ProjLaw G] (x : G C) (f : Value C A) (y : G ((Reg.prod A B))) :
    disp x f (split y).1 ≤ disp x ((Value.comp (Value.inl _ _) f)) y := by
  let g : Value C B := 0
  have h := disp_split_prod_fst ((tensor x x)) f g y (interSplit_right ..).symm
  rw [split_tensor, show f.prod g =
    (Value.comp (((Value.comp (Value.inl _ _) f))) (Value.fst _ _)) from rfl, disp_fst] at h
  exact h

lemma Emit.split_prod_fst {x : G ((Reg.prod A B))} {f : Value A C} {g : Value B D} {y : G ((Reg.prod C D))}
    (h : Emit x (f.prod g) y) (sp : InterSplit x y) : Emit (split x).1 f (split y).1 :=
  (disp_nonpos ..).mp ((disp_split_prod_fst x f g y sp).trans h.disp.le)

lemma Lower.split_fst [ProjLaw G] {x : G ((Reg.prod A B))} {t : ℝ} (h : Lower x t) :
    Lower (split x).1 t := by
  have hh := Emit.split_prod_fst (f := Value.id A) (g := Value.id B) (x := x)
    h.arrow (interSplit_anchor ..)
  rw [split_anchor] at hh
  exact hh

lemma Upper.split_fst [ProjLaw G] {x : G ((Reg.prod A B))} {t : ℝ} (h : Upper x t) :
    Upper (split x).1 t := by
  have hh := Emit.split_prod_fst (f := Value.id A) (g := Value.id B) (y := x)
    h.arrow (interSplit_anchor ..).symm
  rw [split_anchor] at hh
  exact hh

lemma disp_split_prod_snd (x : G ((Reg.prod A B))) (f : Value A C) (g : Value B D) (y : G ((Reg.prod C D)))
    (sp : InterSplit x y) :
    disp (split x).2 g (split y).2 ≤ disp x (f.prod g) y := by
  apply le_of_sq_le_sq _ (disp_nonneg ..)
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (disp_sq_split x f g y sp)

lemma disp_split_snd [ProjLaw G] (x : G ((Reg.prod A B))) (f : Value B C) (y : G C) :
    disp (split x).2 f y ≤ disp x ((Value.comp f (Value.snd _ _))) y := by
  let g : Value A C := 0
  have h := disp_split_prod_snd x g f ((tensor y y)) (interSplit_right ..)
  rw [split_tensor, show g.prod f =
    (Value.comp (Value.inr _ _) (Value.comp f (Value.snd _ _))) from rfl, disp_inr] at h
  exact h

lemma disp_split_target_snd [ProjLaw G] (x : G C) (f : Value C B) (y : G ((Reg.prod A B))) :
    disp x f (split y).2 ≤ disp x ((Value.comp (Value.inr _ _) f)) y := by
  let g : Value C A := 0
  have h := disp_split_prod_snd ((tensor x x)) g f y (interSplit_right ..).symm
  rw [split_tensor, show g.prod f =
    (Value.comp (((Value.comp (Value.inr _ _) f))) (Value.snd _ _)) from rfl, disp_snd] at h
  exact h

lemma Emit.split_prod_snd {x : G ((Reg.prod A B))} {f : Value A C} {g : Value B D} {y : G ((Reg.prod C D))}
    (h : Emit x (f.prod g) y) (sp : InterSplit x y) : Emit (split x).2 g (split y).2 :=
  (disp_nonpos ..).mp ((disp_split_prod_snd x f g y sp).trans h.disp.le)

lemma Lower.split_snd [ProjLaw G] {x : G ((Reg.prod A B))} {t : ℝ} (h : Lower x t) :
    Lower (split x).2 t := by
  have hh := Emit.split_prod_snd (f := Value.id A) (g := Value.id B) (x := x)
    h.arrow (interSplit_anchor ..)
  rw [split_anchor] at hh
  exact hh

lemma Upper.split_snd [ProjLaw G] {x : G ((Reg.prod A B))} {t : ℝ} (h : Upper x t) :
    Upper (split x).2 t := by
  have hh := Emit.split_prod_snd (f := Value.id A) (g := Value.id B) (y := x)
    h.arrow (interSplit_anchor ..).symm
  rw [split_anchor] at hh
  exact hh

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENSplit

/- HW.Information.Basic -/
noncomputable section FromHWInformationBasic

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Information
open Real Finset
open scoped BigOperators Classical

variable {A α : Type*}

lemma info_eq_expect [Fintype A] (f : A → α) :
    info f = 𝔼 a, -Real.log (mass f (f a)) := by
  simp only [info, Fintype.expect_eq_sum_div_card, tsum_fintype, Nat.card_eq_fintype_card]

lemma prob_eq_expect [Fintype A] (p : A → Prop) [DecidablePred p] :
    prob p = 𝔼 a, if p a then (1 : ℝ) else 0 := by
  simp [prob, Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma prob_nonneg (p : A → Prop) : 0 ≤ prob p := by rw [prob]; positivity

lemma mass_nonneg (f : A → α) (i : α) : 0 ≤ mass f i := prob_nonneg _

variable [Finite A]

lemma prob_pos {p : A → Prop} {a : A} (ha : p a) : 0 < prob p := by
  have : Nonempty A := ⟨a⟩
  have : Nonempty {a // p a} := ⟨⟨a, ha⟩⟩
  rw [prob]
  exact div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)

lemma prob_le_one (p : A → Prop) : prob p ≤ 1 := by
  rw [prob]
  exact div_le_one_of_le₀
    (by exact_mod_cast Nat.card_le_card_of_injective _ (@Subtype.val_injective A p))
    (Nat.cast_nonneg _)

lemma mass_pos (f : A → α) (a : A) : 0 < mass f (f a) := prob_pos (a := a) rfl

lemma mass_le_one (f : A → α) (i : α) : mass f i ≤ 1 := prob_le_one _

lemma info_nonneg (f : A → α) : 0 ≤ info f := by
  rw [info]
  exact div_nonneg (tsum_nonneg fun _ => neg_nonneg.mpr
    (log_nonpos (mass_nonneg _ _) (mass_le_one _ _))) (Nat.cast_nonneg _)

lemma prob_mono {p q : A → Prop} (h : ∀ a, p a → q a) : prob p ≤ prob q := by
  let := Fintype.ofFinite A
  rw [prob_eq_expect, prob_eq_expect]
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases ha : p a
  · simp [ha, h a ha]
  · rw [ite_eq_right ha]; split <;> norm_num

end Conjectures.Bsd.SeedC03.HeckeWeil.Information

end
end
end FromHWInformationBasic

/- HW.Information.Law -/
noncomputable section FromHWInformationLaw

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Information
open Finset Real
open scoped BigOperators Classical

variable {A B α β : Type*}

section
variable [Fintype A]

lemma expect_prod [Fintype B] (f : A × B → ℝ) :
    𝔼 x, f x = 𝔼 a, 𝔼 b, f (a, b) := by simpa using expect_product univ univ f

lemma expect_equiv [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    𝔼 a, f (e a) = 𝔼 b, f b := Fintype.expect_equiv e _ _ (fun _ => rfl)

lemma expect_mass (f : A → α) (i : α) [DecidablePred (fun a => f a = i)] :
    (𝔼 a, if f a = i then (1 : ℝ) else 0) = mass f i := (prob_eq_expect _).symm

lemma mass_eq_expect (f : A → α) (i : α) [DecidablePred (fun a => f a = i)] :
    mass f i = 𝔼 a, if f a = i then (1 : ℝ) else 0 := prob_eq_expect _

lemma expect_of_mass (f : A → α) (g : α → ℝ) {s : Finset α} (hs : ∀ a, f a ∈ s) :
    (𝔼 a, g (f a)) = ∑ i ∈ s, mass f i * g i := by
  simp_rw [mass_eq_expect, expect_mul]
  rw [← expect_sum_comm]
  simp [ite_mul, hs]

lemma expect_range (f : A → α) (g : α → ℝ) :
    (𝔼 a, g (f a)) = ∑ i ∈ (Set.finite_range f).toFinset, mass f i * g i :=
  expect_of_mass f g (by simp)

end

section
variable [Finite A]

lemma mass_zero_of_notMem {f : A → α} {i : α} (h : i ∉ Set.range f) :
    mass f i = 0 := by
  let := Fintype.ofFinite A
  have : ∀ a, f a ≠ i := fun a ha => h ⟨a, ha⟩
  simp [mass_eq_expect, this]

lemma sum_mass_of [Nonempty A] (f : A → α) {s : Finset α} (hs : ∀ a, f a ∈ s) :
    ∑ i ∈ s, mass f i = 1 := by
  let := Fintype.ofFinite A
  simpa using (expect_of_mass f (fun _ => 1) hs).symm

lemma sum_mass [Nonempty A] [Fintype α] (f : A → α) : ∑ i, mass f i = 1 :=
  sum_mass_of f (fun _ => mem_univ _)

lemma sum_mass_le (f : A → α) (s : Finset α) : ∑ i ∈ s, mass f i ≤ 1 := by
  cases isEmpty_or_nonempty A
  · simp [mass, prob]
  · rw [← sum_mass_of f (s := s ∪ (Set.finite_range f).toFinset) (by simp)]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left
      (fun _ _ _ => mass_nonneg _ _)

lemma prob_or (p q : A → Prop) :
    prob (fun a => p a ∨ q a) ≤ prob p + prob q := by
  let := Fintype.ofFinite A
  simp only [prob_eq_expect, ← expect_add_distrib]
  refine expect_le_expect fun a _ => ?_
  by_cases hp : p a <;> by_cases hq : q a <;> norm_num [hp, hq]

lemma prob_not [Nonempty A] (p : A → Prop) :
    prob (fun a => ¬ p a) = 1 - prob p := by
  let := Fintype.ofFinite A
  rw [prob_eq_expect, prob_eq_expect, eq_sub_iff_add_eq, ← expect_add_distrib]
  exact (expect_congr rfl (g := fun _ => 1) (fun a _ => by by_cases h : p a <;> simp [h]))
    |>.trans (Fintype.expect_const _)

lemma prob_exists {ι : Type*} [Fintype ι] (p : ι → A → Prop) :
    prob (fun a => ∃ i, p i a) ≤ ∑ i, prob (p i) := by
  let := Fintype.ofFinite A
  simp only [prob_eq_expect]
  rw [← expect_sum_comm]
  refine expect_le_expect fun a _ => ?_
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    simpa only [ite_eq_left hi] using (single_le_sum (f := fun i => if p i a then (1 : ℝ) else 0)
      (by intros; split <;> norm_num) (mem_univ i))
  · exact sum_nonneg fun i _ => by split <;> norm_num

lemma prob_prod [Finite B] (p : A → Prop) (q : B → Prop) :
    prob (fun x : A × B => p x.1 ∧ q x.2) = prob p * prob q := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [prob_eq_expect, expect_prod]
  rw [expect_mul]
  refine expect_congr rfl fun a _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun b _ => ?_
  by_cases hp : p a <;> simp [hp]

lemma mass_prod [Finite B] (f : A → α) (g : B → β) (x : α × β) :
    mass (fun y : A × B => (f y.1, g y.2)) x = mass f x.1 * mass g x.2 := by
  simp only [mass, Prod.ext_iff]
  exact prob_prod (fun a => f a = x.1) (fun b => g b = x.2)

end

section
variable [Finite A] [Nonempty A] [Finite α]

lemma uniform_iff_mass {f : A → α} :
    Uniform f ↔ ∀ i : α, mass f i = (Nat.card α : ℝ)⁻¹ := by
  have : Nonempty α := Nonempty.map f inferInstance
  refine forall_congr' fun i => ?_
  have ha : (Nat.card A : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hc : (Nat.card α : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [mass, prob, ← one_div, div_eq_div_iff ha hc, one_mul]
  norm_cast

lemma Uniform.mass_eq {f : A → α} (h : Uniform f) (i : α) :
    mass f i = (Nat.card α : ℝ)⁻¹ := uniform_iff_mass.mp h i

lemma Uniform.prod [Finite B] [Nonempty B] [Finite β] {f : A → α} {g : B → β}
    (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun x : A × B => (f x.1, g x.2)) := by
  rw [uniform_iff_mass]
  intro i
  rw [mass_prod, hf.mass_eq, hg.mass_eq, Nat.card_prod, Nat.cast_mul, mul_inv]

end

lemma mass_id (A : Type*) (i : A) : mass (fun a : A => a) i = (Nat.card A : ℝ)⁻¹ := by
  simp [mass, prob]

lemma Uniform.expect [Fintype A] [Nonempty A] [Fintype α]
    {f : A → α} (h : Uniform f) (g : α → ℝ) :
    (𝔼 a, g (f a)) = 𝔼 i, g i := by
  rw [expect_of_mass f g (fun _ => mem_univ _), Fintype.expect_eq_sum_div_card]
  simp_rw [h.mass_eq]
  rw [← mul_sum, Nat.card_eq_fintype_card, inv_mul_eq_div]

lemma uniform_iff_expect [Fintype A] [Nonempty A] [Fintype α] {f : A → α} :
    Uniform f ↔ ∀ g : α → ℝ, (𝔼 a, g (f a)) = 𝔼 i, g i := by
  refine ⟨Uniform.expect, fun h => uniform_iff_mass.mpr fun i => ?_⟩
  rw [← mass_id α i, mass_eq_expect, mass_eq_expect]
  exact h (fun j => if j = i then 1 else 0)

lemma uniform_id (A : Type*) : Uniform (fun a : A => a) := by intro; simp

lemma uniform_equiv (e : A ≃ α) : Uniform (fun a => e a) := by
  intro i
  let : Unique {a // e a = i} :=
    ⟨⟨⟨e.symm i, by simp⟩⟩, fun ⟨a, h⟩ => Subtype.ext (e.injective (by simpa using h))⟩
  rw [Nat.card_congr e, Nat.card_unique, one_mul]

lemma Uniform.finite [Finite A] [Nonempty A] {f : A → α} (h : Uniform f) : Finite α := by
  by_contra hc
  have : Infinite α := not_finite_iff_infinite.mp hc
  exact (Nat.card_pos (α := A)).ne (by simpa using h (Classical.ofNonempty))

lemma Uniform.nonempty [Nonempty A] {f : A → α} (_h : Uniform f) : Nonempty α :=
  Nonempty.map f inferInstance

lemma Uniform.surjective [Finite A] [Nonempty A] {f : A → α} (h : Uniform f) :
    Function.Surjective f := by
  intro i
  have : 0 < Nat.card {a // f a = i} :=
    pos_of_mul_pos_left ((h i).symm ▸ Nat.card_pos) (Nat.zero_le (Nat.card α))
  obtain ⟨⟨a, h⟩⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨a, h⟩

section
variable [Finite A] [Nonempty A] {f : A → α}

lemma Uniform.prob_comp (h : Uniform f) (p : α → Prop) :
    prob (fun a => p (f a)) = prob p := by
  have := h.finite
  let := Fintype.ofFinite A
  let := Fintype.ofFinite α
  rw [prob_eq_expect, prob_eq_expect]
  exact h.expect (fun i => if p i then 1 else 0)

lemma Uniform.mass_comp (h : Uniform f) (g : α → β) (i : β) :
    mass (fun a => g (f a)) i = mass g i := h.prob_comp (fun a => g a = i)

lemma Uniform.comp {g : α → β} (hg : Uniform g) (hf : Uniform f) :
    Uniform (fun a => g (f a)) := by
  have := hf.finite
  have := hf.nonempty
  have := hg.finite
  exact uniform_iff_mass.mpr fun i => (hf.mass_comp g i).trans (hg.mass_eq i)

lemma Uniform.of_comp {g : α → β} (hg : Uniform (fun a => g (f a))) (hf : Uniform f) :
    Uniform g := by
  have := hf.finite
  have := hf.nonempty
  have := hg.finite
  exact uniform_iff_mass.mpr fun i => (hf.mass_comp g i).symm.trans (hg.mass_eq i)

lemma Uniform.preimage_iff (h : Uniform f) (g : α → β) :
    Uniform (fun a => g (f a)) ↔ Uniform g :=
  ⟨fun h' => h'.of_comp h, fun h' => h'.comp h⟩

lemma Uniform.info_comp (h : Uniform f) (g : α → β) :
    info (fun a => g (f a)) = info g := by
  have := h.finite
  let := Fintype.ofFinite A
  let := Fintype.ofFinite α
  rw [info_eq_expect, info_eq_expect]
  simp_rw [h.mass_comp g]
  exact h.expect (fun a => -log (mass g (g a)))

lemma Uniform.info_eq (h : Uniform f) : info f = log (Nat.card α) := by
  have := h.finite
  let := Fintype.ofFinite A
  simp [info_eq_expect, h.mass_eq]

end

lemma uniform_fst (A B : Type*) : Uniform (fun x : A × B => x.1) := by
  intro i
  let e : {x : A × B // x.1 = i} ≃ B :=
    ⟨fun x => x.1.2, fun y => ⟨(i, y), rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, mul_comm]

lemma uniform_snd (A B : Type*) : Uniform (fun x : A × B => x.2) := by
  intro i
  let e : {x : A × B // x.2 = i} ≃ A :=
    ⟨fun x => x.1.1, fun y => ⟨(y, i), rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod]

section
variable [Finite A] [Nonempty A] [Finite B] [Nonempty B]

lemma Uniform.pair {f : A → α} (hf : Uniform f) (g : A → B → β)
    (hg : ∀ a, Uniform (g a)) :
    Uniform (fun x : A × B => (f x.1, g x.1 x.2)) := by
  have := hf.finite
  have := (hg Classical.ofNonempty).finite
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  refine uniform_iff_expect.mpr fun w => ?_
  rw [expect_prod, expect_prod, ← hf.expect (fun i => 𝔼 j, w (i, j))]
  exact expect_congr rfl fun a _ => (hg a).expect (fun j => w (f a, j))

lemma uniform_of_right (f : A × B → α) (h : ∀ a, Uniform (fun b => f (a, b))) :
    Uniform f :=
  (uniform_snd A α).comp ((uniform_id A).pair (fun a b => f (a, b)) h)

lemma uniform_of_left (f : A × B → α) (h : ∀ b, Uniform (fun a => f (a, b))) :
    Uniform f := by
  exact Uniform.comp (f := fun x : A × B => (x.2, x.1))
    (uniform_of_right (fun x : B × A => f (x.2, x.1)) h)
    (uniform_equiv (Equiv.prodComm A B))

end

def slackSize (A α : Type*) := max (Nat.card A / Nat.card α) 1

instance : NeZero (slackSize A α) := ⟨by unfold slackSize; omega⟩

abbrev Slack (A α : Type*) := Fin (slackSize A α)

namespace Uniform
variable [Finite A] [Nonempty A] {f : A → α} (h : Uniform f)
include h

lemma card_fiber (i : α) : Nat.card {a // f a = i} = slackSize A α := by
  have := h.finite
  have := h.nonempty
  have hne : Nonempty {a // f a = i} := by
    obtain ⟨a, ha⟩ := h.surjective i; exact ⟨⟨a, ha⟩⟩
  rw [slackSize, ← h i, Nat.mul_div_cancel _ Nat.card_pos, max_eq_left]
  exact Nat.card_pos

def fiberChart (i : α) : {a // f a = i} ≃ Slack A α :=
  Finite.equivFinOfCardEq (h.card_fiber i)

def chart : A ≃ α × Slack A α :=
  (Equiv.sigmaFiberEquiv f).symm.trans <|
    (Equiv.sigmaCongrRight h.fiberChart).trans (Equiv.sigmaEquivProd _ _)

@[simp] lemma chart_fst (x : A) : (h.chart x).1 = f x := rfl

lemma apply_chart_symm (x : α × Slack A α) : f (h.chart.symm x) = x.1 := by
  rw [← h.chart_fst, Equiv.apply_symm_apply]

end Uniform

end Conjectures.Bsd.SeedC03.HeckeWeil.Information

end
end
end FromHWInformationLaw

/- HW.EN.Tag -/
noncomputable section FromHWENTag

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open AR Information Real

variable {A B C : Reg .single} {G : Geo .single} {α β : Type}

abbrev Reg.make (α : Type) [Nonempty α] [Finite α] : Reg .single :=
  @Reg.of α (anyGroup α) _

lemma uniform_coords {f : A () → B ()} (hf : Uniform f) :
    ∃ C, ∃ g : Gate A ((Reg.prod B C)), ∀ a, (g () a).1 = f a :=
  ⟨Reg.make (Slack _ _), fun _ => hf.chart, fun _ => rfl⟩

def tag (G : Geo .single) (A : Reg .single) (f : A () → α) : G A :=
  letI : Nonempty (G A) := ⟨0⟩
  Classical.epsilon (fun x => ∀ {B C : Reg .single} (g : Gate A ((Reg.prod B C))) (e : α ≃ B ()),
    (∀ a, (g () a).1 = e (f a)) → g.act x = (tensor (anchor 1) 0))

variable {f : A () → α}

lemma act_tag_map (G : Geo .single) (g : Gate A ((Reg.prod B C))) (e : α ≃ B ())
    (hg : ∀ a, (g () a).1 = e (f a)) :
    g.act (tag G A f) = (tensor (anchor 1) 0) := by
  let : Nonempty (G A) := ⟨0⟩
  suffices ∃ x : G A, ∀ {B C : Reg .single} (g : Gate A ((Reg.prod B C))) (e : α ≃ B ()),
      (∀ a, (g () a).1 = e (f a)) → g.act x = (tensor (anchor 1) 0) from
    Classical.epsilon_spec this g e hg
  refine ⟨g.symm.act ((tensor (anchor 1) 0)), ?_⟩
  intro B' C' g' e' hg'
  let k : Gate B' B := fun _ => e'.symm.trans e
  apply (k.prod (.refl C')).act_injective
  rw [Gate.act_prod, Gate.act_anchor, Gate.act_refl,
    ← Gate.act_trans, ← Gate.act_trans]
  rw [← anchor_zero, ← anchor_zero]
  apply (lower_anchor zero_le_one).pad
  rintro ⟨⟩ a
  change e (e'.symm (g' () ((g ()).symm a)).1) = _
  rw [hg', Equiv.symm_apply_apply, ← hg, Equiv.apply_symm_apply]

lemma act_tag (G : Geo .single) {f : A () → B ()} (g : Gate A ((Reg.prod B C)))
    (hg : ∀ a, (g () a).1 = f a) :
    g.act (tag G A f) = (tensor (anchor 1) 0) :=
  act_tag_map G g (Equiv.refl _) hg

abbrev regOf (hf : Uniform f) : Reg .single := @Reg.make α hf.nonempty hf.finite

lemma coords (hf : Uniform f) :
    ∃ C, ∃ g : Gate A ((Reg.prod (regOf hf) C)), ∀ a, (g () a).1 = f a :=
  uniform_coords hf

section
variable (G)

lemma tag_map (hf : Uniform f) (e : α ≃ β) :
    tag G A (fun a => e (f a)) = tag G A f := by
  obtain ⟨_, g, hg⟩ := coords hf
  apply g.act_injective
  rw [act_tag G g hg, act_tag_map G g e.symm]
  simpa using hg

lemma tag_pull (hf : Uniform f) (k : Gate B A) :
    k.act (tag G B (fun a => f (k () a))) = tag G A f := by
  obtain ⟨_, g, hg⟩ := coords hf
  apply g.act_injective
  rw [act_tag G g hg, ← Gate.act_trans, act_tag]
  intro a; exact hg _

lemma tag_push (hf : Uniform f) (k : Gate A B) (y : B () → α)
    (hy : ∀ a, y (k () a) = f a) :
    k.act (tag G A f) = tag G B y := by
  have e : y = fun b => f (k.symm () b) := by ext; simp [← hy]
  rw [Gate.act_eq_iff, e, tag_pull G hf]

@[simp] lemma tag_full (A) : tag G A (fun a => a) = anchor 1 := by
  apply (Gate.runit A).symm.act_injective
  rw [act_tag, Gate.act_runit_symm]; intro; rfl

@[simp] lemma tag_fst (A B) : tag G ((Reg.prod A B)) (fun a => a.1) = (tensor (anchor 1) 0) := by
  rw [← Gate.act_refl (tag ..), act_tag]; intro; rfl

@[simp] lemma tag_snd (A B) : tag G ((Reg.prod A B)) (fun a => a.2) = (tensor 0 (anchor 1)) := by
  apply (Gate.swap A B).act_injective
  rw [Gate.act_swap, act_tag]; intro; rfl

lemma tag_left (hf : Uniform f) (B) :
    tag G ((Reg.prod A B)) (fun a => f a.1) = (tensor (tag G A f) 0) := by
  obtain ⟨_, g, hg⟩ := coords hf
  apply ((g.prod (.refl B)).trans (.assoc _ _ _)).act_injective
  rw [act_tag, Gate.act_trans, Gate.act_prod, act_tag G g hg, Gate.act_assoc,
    Gate.act_refl, tensor_zero]
  intro; exact hg _

lemma tag_right (hf : Uniform f) (B) :
    tag G ((Reg.prod B A)) (fun a => f a.2) = (tensor 0 (tag G A f)) := by
  rw [← Gate.act_swap, ← tag_left G hf]
  symm
  apply tag_push
  · exact hf.comp (uniform_fst _ _)
  · intro; rfl

lemma tag_prod (hf : Uniform f) {w : B () → β} (hw : Uniform w) :
    tag G ((Reg.prod A B)) (fun a => (f a.1, w a.2)) = (tensor (tag G A f) (tag G B w)) := by
  obtain ⟨_, g, hg⟩ := coords hf
  obtain ⟨_, k, hk⟩ := coords hw
  apply ((g.prod k).trans (.inter _ _ _ _)).act_injective
  refine (act_tag G _ ?_).trans ?_
  · intro a; exact Prod.ext (hg _) (hk _)
  · rw [Gate.act_trans, Gate.act_prod, act_tag G g hg, act_tag G k hk, Gate.act_inter,
      tensor_anchor, tensor_zero]

lemma len_tag (hf : Uniform f) : len (tag G A f) = log (Nat.card α) := by
  obtain ⟨_, g, hg⟩ := coords hf
  rw [← g.len_act, act_tag G g hg, len_tensor, len_zero, add_zero, len_anchor, Geo.rate_eq,
    Reg.rate_single, mul_one]

lemma size_sq_tag (hf : Uniform f) : size (tag G A f) ^ 2 = log (Nat.card α) := by
  obtain ⟨_, g, hg⟩ := coords hf
  rw [← g.size_act, act_tag G g hg, size_sq_tensor, size_zero, size_sq_anchor, Geo.rate_eq,
    Reg.rate_single]
  change log (Nat.card α) * 1 ^ 2 + 0 ^ 2 = _; ring

lemma size_tag (hf : Uniform f) : size (tag G A f) = √(log (Nat.card α)) := by
  rw [← size_sq_tag G hf, sqrt_sq (size_nonneg _)]

lemma lower_tag (hf : Uniform f) : Lower (tag G A f) 0 := by
  obtain ⟨_, g, hg⟩ := coords hf
  rw [← g.symm_act_act (tag ..), act_tag G g hg, ← anchor_zero]
  exact ((lower_anchor zero_le_one).tensor (lower_anchor le_rfl)).act _

end

variable (G) [Conical G]

lemma cadd_tag_pair {w : A () → β} (h : Uniform (fun a => (f a, w a))) :
    cadd (tag G A f) (tag G A w) = tag G A (fun a => (f a, w a)) := by
  have hf : Uniform f := (uniform_fst _ _).comp h
  have hw : Uniform w := (uniform_snd _ _).comp h
  obtain ⟨t, g, hg⟩ := uniform_coords (B := (Reg.prod (regOf hf) (regOf hw))) h
  apply g.act_injective
  rw [g.act_cadd,
    tag_push G hf g (fun p => p.1.1) (fun a => congrArg Prod.fst (hg a)),
    tag_push G hw g (fun p => p.1.2) (fun a => congrArg Prod.snd (hg a)),
    act_tag G g hg,
    tag_left G (uniform_fst _ _), tag_left G (uniform_snd _ _),
    tag_fst, tag_snd, cadd_tensor, cadd_tensor, cadd_zero, zero_cadd, cadd_zero, tensor_anchor]

lemma tag_recover {f : A () → B ()} (hf : Uniform f) :
    cadd ((tensor 0 (anchor 1)))
      ((Gate.shear (fun _ a => f a)).act ((tensor 0 (anchor 1)))) =
    (tensor (tag G A f) (anch G B 1)) := by
  let e : (B () × B ()) ≃ (B () × B ()) :=
    { toFun p := (p.2, p.2 - p.1)
      invFun p := (p.1 - p.2, p.1)
      left_inv _ := by simp
      right_inv _ := by simp }
  have hp := hf.prod (uniform_id (B ()))
  rw [← tag_snd G A B, tag_push G (B := (Reg.prod A B)) (uniform_snd _ _) _ (fun p => p.2 - f p.1)]
  · rw [cadd_tag_pair]
    · exact (tag_map G hp e).trans ((tag_prod G hf (uniform_id _)).trans (by rw [tag_full]))
    · exact (uniform_equiv e).comp hp
  · intro a; simp

lemma dist_tag {f g : A () → B ()} (hf : Uniform f) (hg : Uniform g) :
    dist (tag G A f) (tag G A g) ≤
      disp (0 : G A) (fun _ a => f a - g a) (anch G B 1) := by
  rw [← dist_tensor_left (y := anch G B 1), ← tag_recover G hf, ← tag_recover G hg]
  apply (dist_cadd_le ..).trans
  rw [dist_self, zero_add, dist_comm, Gate.dist_act_eq, ← Gate.act_trans]
  unfold disp Gate.disp
  apply le_of_eq; congr 3
  apply Gate.ext
  rintro ⟨⟩ a
  simp [sub_eq_add_neg, add_assoc]

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENTag

/- HW.EN.Frame -/
noncomputable section FromHWENFrame

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open G

abbrev pack {α β : Type} : ULift.{1} α × ULift.{1} β ≃ ULift.{1} (α × β) where
  toFun p := ⟨(p.1.down, p.2.down)⟩
  invFun p := (⟨p.down.1⟩, ⟨p.down.2⟩)

abbrev frame (s : Scale) : Frame where
  Reg := Reg s
  box := Reg.prod
  unit := Reg.unit s
  Gate A B := ULift (Gate A B)
  Ω := ULift s.idx
  axes :=
    let i := Classical.choice (Filter.nonempty_of_mem (f := s.l) Filter.univ_mem).to_subtype
    ⟨⟨i.val⟩⟩
  L A ω := ULift (A ω.down)
  pack := pack
  eval g ω := (Equiv.ulift.trans (g.down ω.down)).trans Equiv.ulift.symm
  faithful := by
    intro A B g h e
    have : g.down = h.down := by
      funext i
      exact Equiv.ext fun x => congrArg ULift.down (e ⟨i⟩ ⟨x⟩)
    cases g; cases h; congr
  id A := ⟨Gate.refl A⟩
  inv g := ⟨g.down.symm⟩
  seq g h := ⟨g.down.trans h.down⟩
  par g h := ⟨g.down.prod h.down⟩
  swap A B := ⟨Gate.swap A B⟩
  assoc A B C := ⟨Gate.assoc A B C⟩
  unitor A := ⟨Gate.runit A⟩
  eval_id := by intros; rfl
  eval_inv := by intros; rfl
  eval_seq := by intros; rfl
  eval_par := by intros; rfl
  eval_swap := by intros; rfl
  eval_assoc := by intros; rfl
  eval_unitor := by intros; rfl

variable {s : Scale} {A B C D : Reg s}

abbrev Gate.up (g : Gate A B) : (frame s).Gate A B := ⟨g⟩

lemma Gate.up_inter :
    (Gate.inter A B C D).up = (frame s).shuffle A B C D := rfl

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENFrame
