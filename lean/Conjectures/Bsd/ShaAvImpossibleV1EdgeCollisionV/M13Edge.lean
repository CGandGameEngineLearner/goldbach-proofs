import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M12Edge

/-!
ShaAV EdgeCollisionV port part 13/20 (8 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Game.Support ===
/-!
## Existence and projection of minimizers

Existence on a rank lattice by taking limsup of near minimizers.
Projection: when the objective is built from negative pairings with
flags living on a complete sublattice D, the minimizer may be taken
in D as well, by projecting an indicator to the flag cone over D.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Set Topology

section
variable {p : Param} {L : Type*} [RankLat L]

lemma Submod.exists_min {f : L → ℝ} (hf : Submod f) (hc : Continuous f)
    (I : Seg L) (hb : BddBelow (f '' (I : Set L))) :
    ∃ x ∈ I, ∀ y ∈ I, f x ≤ f y := by
  let a := sInf (f '' (I : Set L))
  have lower (x) (h : x ∈ I) : a ≤ f x := csInf_le hb ⟨x, h, rfl⟩
  have ex (n : ℕ) : ∃ x ∈ I, f x ≤ a + (1/2)^(n+1) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt (I.coe_nonempty.image f)
      (show a < a + (1/2)^(n+1) by simp)
    exact ⟨x, hx, h.le⟩
  choose x hx hx' using ex
  let z : ℕ → ℕ → L := Nat.rec x (fun _ u n => x n ⊔ u (n+1))
  have hz (k n) : z k n ∈ I ∧ f (z k n) ≤ a + (1/2)^n := by
    induction k generalizing n with
    | zero =>
      refine ⟨hx n, (hx' n).trans ?_⟩
      exact add_le_add_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) _
    | succ k ih =>
      obtain ⟨hm, ht⟩ := ih (n+1)
      refine ⟨I.sup_mem (hx n) hm, ?_⟩
      change f (x n ⊔ z k (n+1)) ≤ _
      linarith [hx' n, lower _ (I.inf_mem (hx n) hm), hf (x n) (z k (n+1)),
        pow_succ (1/2 : ℝ) n]
  have mono (n) : Monotone (fun k => z k n) := by
    refine monotone_nat_of_le_succ (fun k => ?_)
    induction k generalizing n with
    | zero => exact le_sup_left
    | succ k ih => exact sup_le_sup_left (ih _) _
  let y (n : ℕ) := ⨆ k, z k n
  have hy (n) : y n ∈ I :=
    ⟨le_iSup_of_le 0 (hz 0 n).1.1, iSup_le (fun k => (hz k n).1.2)⟩
  have anti : Antitone y :=
    antitone_nat_of_succ_le (fun n => iSup_le (fun k => le_iSup_of_le (k+1) le_sup_right))

  refine ⟨⨅ n, y n, ⟨le_iInf (fun n => (hy n).1), iInf_le_of_le 0 (hy 0).2⟩,
    fun u hu => le_trans ?_ (lower u hu)⟩
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1/2:ℝ) < 1)).const_add a
  rw [add_zero] at hp
  refine le_of_tendsto_of_tendsto' ((hc.tendsto _).comp (tendsto_atTop_iInf anti)) hp (fun n => ?_)
  exact le_of_tendsto' ((hc.tendsto _).comp (tendsto_atTop_iSup (mono n))) (fun k => (hz k n).2)

lemma Game.exists_opt (g : Game p L) (I : Seg L) (z : ℝ) (hc : Continuous (g.obj z)) :
    ∃ x, g.Opt I z x := by
  have hb : BddBelow (g.obj z '' (I : Set L)) := by
    refine ⟨Real.exp (K p * z) * g.a I.fst - g.b I.snd, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    unfold Game.obj
    gcongr
    · exact g.mono_a hx.1
    · exact g.mono_b hx.2
  obtain ⟨x,hx,h⟩ := Submod.exists_min (g.obj_sub z) hc I hb
  exact ⟨x, hx, fun hy => h _ hy⟩

end


section

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (D : CompleteSublattice L)

/-- Level projection of a cut. -/
def projCut (x : L) (t : ℝ) : L :=
  cut (livesProj D (indic x)) t

lemma projCut_mem {I : Seg L} (ha : I.fst ∈ D) (hb : I.snd ∈ D)
    {x : L} (hx : x ∈ I) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    projCut D x t ∈ I := by
  have l := cut_mono (livesProj_mono (X := F L) D (ind_mono hx.1)) t
  have r := cut_mono (livesProj_mono (X := F L) D (ind_mono hx.2)) t
  rw [livesProj_fixed _ (lives_indic.mpr ha), cut_ind_of_mem _ ht.1 ht.2] at l
  rw [livesProj_fixed _ (lives_indic.mpr hb), cut_ind_of_mem _ ht.1 ht.2] at r
  exact ⟨l,r⟩

/-- Test costs do not increase on average upon level projection. -/
structure ProjectsCost (f : L → ℝ) : Prop where
  cont : Continuous f
  int (x : L) : IntegrableOn (fun t => f (projCut D x t)) (Ioc 0 1)
  le (x : L) : (∫ t in Ioc (0 : ℝ) 1, f (projCut D x t)) ≤ f x

lemma projectsCost_pair {y : F L} (hy : Lives D y) :
    ProjectsCost D (fun x => -pair (indic x) y) := by
  let p (x : L) := livesProj D (indic x)
  have e (x : L) :
      layer (fun U => pair (ind U) y) (p x) =
        (Ioc 0 1).indicator (fun t => pair (indic (projCut D x t)) y) := by
    have hl := livesProj_mono (X := F L) D (inCap_ind x).1
    have hr := livesProj_mono (X := F L) D (inCap_ind x).2
    rw [livesProj_fixed (X := F L) D (lives_anchor (X := F L) D 0)] at hl
    rw [livesProj_fixed (X := F L) D (lives_anchor (X := F L) D 1)] at hr
    have cap : InCap 0 1 (p x) := ⟨hl, hr⟩
    ext t
    unfold layer
    split
    · rename_i ht
      rw [cap.cut_top ht, sub_self, indicator_of_notMem (fun (h : t ∈ Ioc 0 1) => ht.not_gt h.1)]
    · rename_i ht
      rw [sub_zero]
      rcases le_or_gt t 1 with h|h
      · rw [indicator_of_mem (show t ∈ Ioc 0 1 from ⟨not_le.mp ht, h⟩)]
        rfl
      · rw [cap.cut_bot h, indicator_of_notMem (fun (hh : t ∈ Ioc 0 1) => h.not_ge hh.2)]
        simp
  constructor
  · exact (ar_cont_pair (continuous_ind (X := F L)) continuous_const).neg
  · intro x
    have h := @integrable_layer_pair _ inferInstance _ (p x) y
    rw [e, integrable_indicator_iff measurableSet_Ioc] at h
    exact h.neg
  · intro x
    rw [integral_neg, ← integral_indicator measurableSet_Ioc, ← e, integral_layer_pair]
    exact neg_le_neg (livesProj_pair (X := F L) D (indic x) hy)

variable {D} {f g : L → ℝ}

lemma ProjectsCost.add (hf : ProjectsCost D f) (hg : ProjectsCost D g) :
    ProjectsCost D (fun x => f x + g x) := by
  refine ⟨hf.cont.add hg.cont, fun x => (hf.int x).add (hg.int x), fun x => ?_⟩
  rw [integral_add (hf.int x) (hg.int x)]
  exact add_le_add (hf.le x) (hg.le x)

lemma ProjectsCost.mul (hf : ProjectsCost D f) {c : ℝ} (hc : 0 ≤ c) :
    ProjectsCost D (fun x => c * f x) := by
  refine ⟨continuous_const.mul hf.cont, fun x => (hf.int x).const_mul c, fun x => ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hf.le x) hc

open scoped BigOperators

lemma projectsCost_avg {ι : Type*} [Fintype ι] {f : ι → L → ℝ}
    (h : ∀ i, ProjectsCost D (f i)) : ProjectsCost D (fun x => 𝔼 i, f i x) := by
  simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  refine ProjectsCost.mul ?_ (by positivity)
  constructor
  · exact continuous_finsetSum _ (fun i _ => (h i).cont)
  · exact fun x => integrable_finsetSum _ (fun i _ => (h i).int x)
  · intro x
    rw [integral_finsetSum _ (fun i _ => (h i).int x)]
    exact Finset.sum_le_sum (fun i _ => (h i).le x)

lemma Game.exists_opt_mem {p : Param} (g : Game p L) (I : Seg L) (z : ℝ)
    (hp : ProjectsCost D (g.obj z)) (ha : I.fst ∈ D) (hb : I.snd ∈ D) :
    ∃ x ∈ D, g.Opt I z x := by
  obtain ⟨x, hx⟩ := g.exists_opt I z hp.cont
  obtain ⟨t, ht, h⟩ := exists_le_setAverage (by simp) (by simp) (hp.int x)
  simp [setAverage_eq] at h
  exact ⟨projCut D x t, livesProj_lives D (indic x) t, projCut_mem D ha hb hx.mem ht,
    fun hy => h.trans ((hp.le x).trans (hx.le hy))⟩

end

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Game.Support ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Action ===
/-!
# Gate action on flags
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR
open scoped unitInterval

variable {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate)

lemma cut_gateAct (x : X) (t : ℝ) : cut (gateAct ρ g x) t = ρ g (cut x t) :=
  (ρ g).toPush.cut_push x t

@[simp] lemma gateAct_one (x : X) : gateAct ρ 1 x = x := by
  apply cut_ext; intro t
  rw [cut_gateAct, map_one]; rfl

lemma gateAct_mul (h : Gate) (x : X) :
    gateAct ρ (g * h) x = gateAct ρ g (gateAct ρ h x) := by
  apply cut_ext; intro t
  simp only [cut_gateAct, map_mul, RIso.mul_apply]

@[simp] lemma gateAct_inv_cancel (x : X) :
    gateAct ρ g (gateAct ρ g⁻¹ x) = x := by
  rw [← gateAct_mul, mul_inv_cancel, gateAct_one]

@[simp] lemma inv_gateAct_cancel (x : X) :
    gateAct ρ g⁻¹ (gateAct ρ g x) = x := by
  rw [← gateAct_mul, inv_mul_cancel, gateAct_one]

lemma isometry_gateAct : Isometry (gateAct ρ g) :=
  (ρ g).isometry_push

@[simp] lemma dist_gateAct (x y : X) : dist (gateAct ρ g x) (gateAct ρ g y) = dist x y :=
  (isometry_gateAct ρ g).dist_eq ..

@[simp] lemma gateAct_zero : gateAct ρ g 0 = 0 := (ρ g).toPush.push_zero

@[simp] lemma size_gateAct (x : X) : size (gateAct ρ g x) = size x := by
  rw [size, ← gateAct_zero ρ g, dist_gateAct, size]

@[simp] lemma pair_gateAct (x y : X) : pair (gateAct ρ g x) (gateAct ρ g y) = pair x y := by
  simp [pair]

@[simp] lemma len_gateAct (x : X) : len (gateAct ρ g x) = len x :=
  ((ρ g).embed.toGrade.len_push x).trans (one_mul _)

@[simp] lemma gap_gateAct (x y : X) : gap (gateAct ρ g x) (gateAct ρ g y) = gap x y :=
  ((ρ g).embed.gap_push x y).trans (one_mul _)

@[simp] lemma displ_gateAct (x y : X) :
    displ (gateAct ρ g x) (gateAct ρ g y) = displ x y :=
  ((ρ g).embed.displ_push x y).trans (by simp)

@[simp] lemma marginal_gateAct (x : X) :
    displ 0 (gateAct ρ g x) = displ 0 x := by
  simpa using displ_gateAct ρ g 0 x

lemma gateAct_dil (s : ℝ) (x : X) :
    gateAct ρ g (dil s x) = dil s (gateAct ρ g x) :=
  (ρ g).toPush.push_dil ..

lemma gateAct_cadd (x y : X) :
    gateAct ρ g (cadd x y) = cadd (gateAct ρ g x) (gateAct ρ g y) :=
  (ρ g).embed.push_cadd ..

lemma gateAct_chord (x y : X) (t : I) :
    gateAct ρ g (chord x y t) = chord (gateAct ρ g x) (gateAct ρ g y) t :=
  (ρ g).embed.push_chord ..

lemma gateAct_shift (x : X) (s : ℝ) :
    gateAct ρ g (shift x s) = shift (gateAct ρ g x) s :=
  (ρ g).toPush.push_shift ..

lemma gateAct_clip (x : X) (a b : ℝ) :
    gateAct ρ g (clip x a b) = clip (gateAct ρ g x) a b :=
  (ρ g).toPush.push_clip ..

lemma gateAct_inf (x y : X) :
    gateAct ρ g (x ⊓ y) = gateAct ρ g x ⊓ gateAct ρ g y :=
  (ρ g).embed.push_inf ..

lemma gateAct_sup (x y : X) :
    gateAct ρ g (x ⊔ y) = gateAct ρ g x ⊔ gateAct ρ g y :=
  (ρ g).embed.push_sup ..

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Action ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Layered ===
/-!
# Testing an inequality on indicators
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {X Y : Type*} [Flags X] [Flags Y]

/-- A function on flags that is recovered from its values on indicators
by layer integration. -/
def Layered (f : X → ℝ) : Prop :=
  ∀ x, Integrable (layer (fun U => f (ind U)) x) ∧
    (∫ t, layer (fun U => f (ind U)) x t) = f x

namespace Layered

variable {f g : X → ℝ}

theorem le (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t))) :
    f x ≤ g x := by
  rw [← (hf x).2, ← (hg x).2]
  apply integral_mono (hf x).1 (hg x).1
  intro t
  rw [layer, layer, ht]
  exact sub_le_sub (h t) le_rfl

theorem zero : Layered (fun _ : X => 0) := by
  intro x
  rw [show layer (fun _ => 0) x = 0 from funext fun _ => by simp [layer]]
  simp

theorem add (hf : Layered f) (hg : Layered g) : Layered (fun x => f x + g x) := by
  intro x
  have e : layer (fun U => f (ind U) + g (ind U)) x =
      (fun t => layer (fun U => f (ind U)) x t + layer (fun U => g (ind U)) x t) := by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hf x).1.add (hg x).1, by rw [integral_add (hf x).1 (hg x).1, (hf x).2, (hg x).2]⟩

theorem const_mul (hf : Layered f) (c : ℝ) : Layered (fun x => c * f x) := by
  intro x
  have e : layer (fun U => c * f (ind U)) x =
      (fun t => c * layer (fun U => f (ind U)) x t) := by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hf x).1.const_mul _, by rw [integral_const_mul, (hf x).2]⟩

theorem sub (hf : Layered f) (hg : Layered g) : Layered (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.const_mul (-1))

theorem sum {ι : Type*} {s : Finset ι} {g : ι → X → ℝ}
    (h : ∀ i ∈ s, Layered (g i)) : Layered (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pair_left (y : X) : Layered (fun x => pair x y) :=
  fun x => ⟨integrable_layer_pair x y, integral_layer_pair x y⟩

theorem pair_right (y : X) : Layered (fun x => pair y x) := by
  simpa only [pair_comm _ y] using (pair_left y)

theorem len : Layered (fun x : X => len x) := by
  simpa only [pair_anchor, one_mul] using (pair_left (anchor 1 : X))

theorem comp_push {c : ℝ} {p : Obj Y → Obj X} (hf : Layered f) (hp : Push c p) :
    Layered (fun y => f (push p y)) := by
  intro y
  have e : layer (fun U => f (push p (ind U))) y =
      layer (fun U => f (ind U)) (push p y) := by
    funext t
    rw [layer, layer, hp.cut_push, hp.push_ind, hp.push_ind, hp.top]
  rw [e]
  exact hf _

end Layered
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Layered ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Round ===
/-!
# Rounding for thermal packing
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real Filter Topology

universe u
variable (p : Param)

private lemma exPow (x : ℝ) (n : ℕ) : ∃ y : ℝ, y = x ^ n := ⟨x ^ n, rfl⟩
private lemma exPow_pos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < (exPow x n).choose := by
  rw [(exPow x n).choose_spec]; exact pow_pos hx n
def δ : ℝ := 1 / (exPow p.P 3000).choose

lemma P_ge_big (p : Param) : (10 : ℝ) ^ 100000 ≤ p.P := by
  have hstep : (10 : ℝ) ≤ Real.exp ((1e100 : ℝ) / 100000) := by
    have h1 := Real.add_one_le_exp ((1e100 : ℝ) / 100000)
    norm_num at h1 ⊢; linarith
  have hpow : (10 : ℝ) ^ 100000 ≤ Real.exp 1e100 := by
    calc (10 : ℝ) ^ 100000 ≤ (Real.exp ((1e100 : ℝ) / 100000)) ^ 100000 :=
        pow_le_pow_left₀ (by norm_num) hstep 100000
      _ = Real.exp ((100000 : ℕ) * ((1e100 : ℝ) / 100000)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1e100 := by congr 1; norm_num
  have htX : (p.t : ℝ) ≤ p.X := by
    change (p.t : ℝ) ≤ (p.r : ℝ); rw [p.r_eq]
    exact_mod_cast (Nat.lt_two_pow_self (n := p.t)).le
  have hX1 : (1 : ℝ) ≤ p.X := by
    have : (1 : ℝ) ≤ (p.t : ℝ) := by exact_mod_cast p.t_pos
    linarith
  have hXP : p.X ≤ p.P := by
    dsimp [Param.P]
    have h10 : p.X ≤ p.X ^ 10 := by
      calc p.X = p.X ^ 1 := (pow_one _).symm
        _ ≤ p.X ^ 10 := pow_le_pow_right₀ hX1 (by decide)
    calc p.X ≤ p.X ^ 10 := h10
      _ = (p.X ^ 10) ^ 1 := (pow_one _).symm
      _ ≤ (p.X ^ 10) ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
  exact hpow.trans (p.t_big.trans (htX.trans hXP))

lemma P_ge_two (p : Param) : (2 : ℝ) ≤ p.P :=
  calc (2 : ℝ) ≤ (10 : ℝ) ^ 1 := by norm_num
    _ ≤ (10 : ℝ) ^ 100000 := pow_le_pow_right₀ (by norm_num) (by decide)
    _ ≤ p.P := P_ge_big p

lemma P_ge_ten (p : Param) : (10 : ℝ) ≤ p.P :=
  calc (10 : ℝ) = (10 : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (10 : ℝ) ^ 100000 := pow_le_pow_right₀ (by norm_num) (by decide)
    _ ≤ p.P := P_ge_big p

lemma P_ge_100 (p : Param) : (100 : ℝ) ≤ p.P :=
  calc (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
    _ ≤ (10 : ℝ) ^ 100000 := pow_le_pow_right₀ (by norm_num) (by decide)
    _ ≤ p.P := P_ge_big p

lemma P_ge_pow_le (p : Param) (k : ℕ) (hk : k ≤ 100000) : (10 : ℝ) ^ k ≤ p.P :=
  (pow_le_pow_right₀ (by norm_num) hk).trans (P_ge_big p)

lemma h_le_P (p : Param) : p.h ≤ p.P := by
  have h1 : p.h ≤ p.X - 1 := Real.log_le_sub_one_of_pos p.X_pos
  have hX1 : (1 : ℝ) ≤ p.X := by
    have : (1 : ℝ) ≤ (p.t : ℝ) := by exact_mod_cast p.t_pos
    have htX : (p.t : ℝ) ≤ p.X := by
      change (p.t : ℝ) ≤ (p.r : ℝ); rw [p.r_eq]
      exact_mod_cast (Nat.lt_two_pow_self (n := p.t)).le
    linarith
  have hXP : p.X ≤ p.P := by
    dsimp [Param.P]
    have h10 : p.X ≤ p.X ^ 10 := by
      calc p.X = p.X ^ 1 := (pow_one _).symm
        _ ≤ p.X ^ 10 := pow_le_pow_right₀ hX1 (by decide)
    calc p.X ≤ p.X ^ 10 := h10
      _ = (p.X ^ 10) ^ 1 := (pow_one _).symm
      _ ≤ (p.X ^ 10) ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
  linarith

lemma δ_eq (p : Param) : δ p = 1 / p.P ^ 3000 := by
  change 1 / (exPow p.P 3000).choose = _; rw [(exPow p.P 3000).choose_spec]

private lemma pow_3000_eq (x : ℝ) : x ^ 3000 = (x ^ 100) ^ 30 := by rw [← pow_mul]
lemma δ_eq_factored (p : Param) : δ p = 1 / (p.P ^ 100) ^ 30 := by
  rw [δ_eq, pow_3000_eq]

lemma δ_le_div_pow (p : Param) (k : ℕ) (hk : k ≤ 2999) : δ p ≤ 1 / p.P ^ k := by
  rw [δ_eq]
  exact one_div_le_one_div_of_le (pow_pos p.P_pos k)
    (pow_le_pow_right₀ (by linarith [P_ge_two p]) (by omega))

lemma c_div_P_pow (p : Param) {c : ℝ} {a b : ℕ} (hc : c ≤ p.P) (h : a + 1 ≤ b) :
    c / p.P ^ b ≤ 1 / p.P ^ a := by
  rw [div_le_div_iff₀ (pow_pos p.P_pos b) (pow_pos p.P_pos a), one_mul]
  calc c * p.P ^ a ≤ p.P * p.P ^ a := mul_le_mul_of_nonneg_right hc (pow_pos p.P_pos a).le
    _ = p.P ^ (a + 1) := by rw [pow_succ']
    _ ≤ p.P ^ b := pow_le_pow_right₀ (by linarith [P_ge_two p]) h

lemma δ_pos : 0 < δ p :=
  one_div_pos.mpr (exPow_pos p.P p.P_pos 3000)

lemma hasGrid :
    ∃ g : Levels, g.lo = -(2*p.P) ∧ g.hi = 2*p.P ∧ g.mesh ≤ δ p / 2 :=
  Levels.exists_fine (by
    have h0 : 0 ≤ 2 * p.P := mul_nonneg two_pos.le p.P_pos.le
    exact (neg_nonpos.mpr h0).trans h0) (div_pos (δ_pos p) two_pos)

def grid := (hasGrid p).choose

variable {X : Type u} [Flags X]

/-- Round on a fine mesh after clipping, then center. -/
def mesh (x : X) : X :=
  shift ((grid p).round x) (-len ((grid p).round x))

lemma mesh_len (hn : rate X = 1) (x : X) : len (mesh p x) = 0 := by
  simp [mesh, len_shift, hn]

lemma mesh_simple (x : X) : Simple (mesh p x) :=
  ((grid p).supports_round x).simple.shift _

lemma mesh_cut (x : X) (P : Obj X → Prop) (ht : P ⊤) (hb : P ⊥)
    (hx : ∀ t, P (cut x t)) (t) : P (cut (mesh p x) t) := by
  rw [mesh, cut_shift]
  exact ((grid p).supports_round x).cases_cut ht hb (fun i => by rw [Levels.cut_round]; apply hx) _

lemma grid_spec :
    (grid p).lo = -(2*p.P) ∧ (grid p).hi = 2*p.P ∧ (grid p).mesh ≤ δ p / 2 :=
  (hasGrid p).choose_spec

lemma mesh_cap (hn : rate X = 1) (x : X) : InCap (-(p.P^2)) (p.P^2) (mesh p x) := by
  have h := ((grid p).supports_round x).cap
  rw [(grid_spec p).1, (grid_spec p).2.1] at h
  have l := len_mono h.1
  have r := len_mono h.2
  rw [len_anchor, hn] at l r
  have : 4*p.P ≤ p.P^2 := by nlinarith [P_ge_ten p]
  refine (h.shift _).mono ?_ ?_ <;> linarith

private lemma my_pow_pos {x : ℝ} (hx : 0 < x) : ∀ n : ℕ, 0 < x ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ]; exact mul_pos (my_pow_pos hx n) hx

set_option maxRecDepth 20000 in
private lemma clip_exp_bound (P : ℝ) (hp : 0 < P) (h246 : (10 : ℝ) ^ 246 ≤ P) :
    2 * 2 * (exp P)⁻¹ ≤ (1 / (P ^ 100) ^ 30 / 2) ^ 2 := by
  have hpos100 : 0 < P ^ 100 := my_pow_pos hp 100
  have hpos60 : 0 < (P ^ 100) ^ 60 := my_pow_pos hpos100 60
  have h1 : 16 * (P ^ 100) ^ 60 ≤ exp P := by
    rw [← Real.log_le_iff_le_exp (mul_pos (by norm_num) hpos60),
      Real.log_mul (by norm_num) hpos60.ne', Real.log_pow, Real.log_pow]
    have hlog16 : Real.log 16 ≤ 15 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hlogP : Real.log P ≤ Real.sqrt P * 2 := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
      rw [Real.log_sqrt hp.le] at h; linarith only [h]
    have hbig : (12030 : ℝ) ≤ Real.sqrt P := by
      rw [Real.le_sqrt (by norm_num) hp.le]
      calc (12030 : ℝ) ^ 2 ≤ ((10 : ℝ) ^ 5) ^ 2 := by gcongr; norm_num
        _ = (10 : ℝ) ^ 10 := by rw [← pow_mul]
        _ ≤ (10 : ℝ) ^ 246 := pow_le_pow_right₀ (by norm_num) (by decide)
        _ ≤ P := h246
    have hmul : 6000 * Real.log P ≤ 12000 * Real.sqrt P := by linarith only [hlogP]
    have h15 : (15 : ℝ) ≤ 30 * Real.sqrt P := by linarith only [hbig]
    have hsq2 : 12030 * Real.sqrt P ≤ P := by
      have h := mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg P)
      rwa [Real.mul_self_sqrt hp.le] at h
    rw [Nat.cast_ofNat, Nat.cast_ofNat]; linarith only [hlog16, hmul, h15, hsq2]
  have hrhs : (1 / (P ^ 100) ^ 30 / 2) ^ 2 = 1 / (4 * (P ^ 100) ^ 60) := by
    rw [div_div, one_div_pow, mul_pow, ← pow_mul, mul_comm ((P ^ 100) ^ 60) (2 ^ 2),
      show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [show 2 * 2 * (exp P)⁻¹ = 4 / exp P by ring, hrhs,
    div_le_div_iff₀ (exp_pos _) (mul_pos (by norm_num) hpos60)]
  linarith only [h1]

private lemma clip_point {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (max (min t a) (-a) - t)^2 ≤ 2 * exp (-a) * (exp t + exp (-t)) := by
  have h (s) (hs : a ≤ s) : (s-a)^2 ≤ 2 * exp (-a) * exp s := by
    have k := pow_div_factorial_le_exp _ (sub_nonneg.mpr hs) 2
    norm_num [Nat.factorial] at k
    rw [mul_assoc, ←exp_add, neg_add_eq_sub]
    linarith
  rw [mul_add]
  rcases le_total a t with ht|ht
  · rw [min_eq_right ht, max_eq_left (by linarith), show (a-t)^2 = (t-a)^2 by ring]
    exact (h t ht).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_left ht]
  rcases le_total (-a) t with h'|h'
  · rw [max_eq_left h', sub_self]
    rw [zero_pow (by decide)]
    positivity
  · rw [max_eq_right h', show -a-t = -t-a by ring]
    exact (h (-t) (by linarith)).trans (le_add_of_nonneg_left (by positivity))

variable [FlagTheory.{u}] {p} {x : X}

structure Regular (p : Param) (x : X) : Prop where
  norm : rate X = 1
  center : len x = 0
  upper : Bnd 0 x 1 p.P
  lower : Bnd x 0 1 p.P

lemma Regular.clip_dist (h : Regular p x) :
    dist x (clip x (-(2*p.P)) (2*p.P)) ≤ δ p / 2 := by
  apply le_of_sq_le_sq _ (div_nonneg (δ_pos p).le (by norm_num))
  rw [dist_sq_clip]
  have plus : Bill (displ 0 x) (fun t => exp t) (exp p.P) := by
    simpa [Moment] using h.upper.moment
  have minus : Bill (displ 0 x) (fun t => exp (-t)) (exp p.P) := by
    simpa [Moment] using h.lower.reverse
  refine (((plus.add minus).scale (by positivity)).mono (by fun_prop)
    (fun _ => sq_nonneg _) (clip_point (mul_nonneg two_pos.le p.P_pos.le))).bound.trans ?_
  rw [← two_mul, mul_mul_mul_comm, ← exp_add, show -(2*p.P)+p.P = -p.P by ring, δ_eq_factored, Real.exp_neg]
  exact clip_exp_bound p.P p.P_pos (P_ge_pow_le p 246 (by decide))

lemma Regular.dist_mesh (h : Regular p x) : dist x (mesh p x) ≤ δ p := by
  rw [dist_comm]
  have dc : dist (mesh p x) x ≤ dist ((grid p).round x) x := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [mesh, dist_sq_shift, h.norm, h.center]
    nlinarith
  have k := (grid p).dist_round_clip x
  rw [(grid_spec p).1, (grid_spec p).2.1, h.norm, sqrt_one, one_mul] at k
  exact dc.trans ((dist_triangle_right ..).trans ((add_le_add
    (k.trans (grid_spec p).2.2) h.clip_dist).trans_eq (add_halves _)))

lemma Regular.cost_mesh (h : Regular p x) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 ≤ w →
      Bnd (dil w x) (dil w (mesh p x)) (δ p) (δ p * w^2) ∧
      Bnd (dil w (mesh p x)) (dil w x) (δ p) (δ p * w^2) := by
  have l : len x = len (mesh p x) := h.center.trans (mesh_len p h.norm x).symm
  have cap := mesh_cap p h.norm x
  have f := h.lower.trans (Bnd.of_le h.norm one_pos cap.2)
  have g : 0 ≤ shift (mesh p x) (p.P^2) := by
    refine le_trans ?_ (shift_le_shift cap.1 (le_refl (p.P^2)))
    rw [anchor, shift_shift, neg_add_cancel, shift_zero]
  have g' := (Bnd.of_le h.norm one_pos g).trans h.upper
  filter_upwards [f.eventually g' h.norm l (δ_pos p) h.dist_mesh,
    g'.eventually f h.norm l.symm (δ_pos p) ((dist_comm ..).trans_le h.dist_mesh)]
    with w h₁ h₂ hw using ⟨h₁ hw, h₂ hw⟩

end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Round ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Mass ===
/-!
## Thermal mass from a score

Using the exponential divided by the exponent (so the transform
is monotone for either sign), read the mass on cuts via the flag
pairing. Negative exponent gives submodular, positive gives supermodular.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]

def heat (a : ℝ) (x : F L) : F L := rescore (fun t => exp (a*t) / a) x

omit [FlagTheory.{u}] in
lemma heatFn_mono (a : ℝ) : Monotone (fun t => exp (a*t) / a) := by
  intro t s h
  rcases le_total 0 a with h'|h'
  · exact div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h h')) h'
  · exact div_le_div_of_nonpos_of_le h' (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h h'))

def pot (a : ℝ) (x : F L) (U : L) : ℝ := pair (indic U) (heat a x)
def mass (a : ℝ) (x : F L) (U : L) : ℝ := a * pot a x U

variable (a : ℝ) {x y : F L}

lemma heat_mem {S} (hs : MaxFlat S) (hx : x ∈ S) (cx : Capped x) :
    heat a x ∈ S := hs.rescore_mem (heatFn_mono a) hx cx

lemma heat_lives {D} (hx : Lives D x) (cx : Capped x) : Lives D (heat a x) :=
  hx.rescore (heatFn_mono a) cx

lemma ae_heat {S μ} (hs : MaxFlat S) (m : ScoreLaw S μ) (hx : x ∈ S) (cx : Capped x) :
    ∀ᵐ ω ∂μ, ω (heat a x) = exp (a * ω x) / a :=
  m.ae_rescore hs (heatFn_mono a) (by fun_prop) hx cx

lemma pot_supermod (x : F L) : Supermod (pot a x) := by
  intro U V
  unfold pot indic
  rw [ind_inf, ind_sup]
  exact pair_supermod ..

lemma pot_mono (cx : Capped x) (cy : Capped y) (h : x ≤ y) (I : Seg L) :
    I.d (pot a x) ≤ I.d (pot a y) := by
  have hp := pair_mono_diff (ind_mono (X := F L) I.fst_le_snd)
    (show heat a x ≤ heat a y from rescore_mono (heatFn_mono a) cx cy h)
  exact hp

lemma pot_shift (cx : Capped x) (s : ℝ) (U : L) :
    pot a (shift x s) U = exp (a*s) * pot a x U := by
  obtain ⟨S,hs,hx,-⟩ := exists_maxFlat_pair x x
  obtain ⟨μ,m⟩ := hs.scores
  have he : heat a (shift x s) = dil (exp (a*s)) (heat a x) := by
    have hs' := hs.shift_mem hx s
    refine m.eq_of_ae hs (heat_mem a hs hs' (cx.shift _))
      (hs.flat.dil_mem (heat_mem a hs hx cx) _) ?_
    filter_upwards [ae_heat a hs m hs' (cx.shift _), m.ae_shift hx s,
      m.ae_dil (heat_mem a hs hx cx) (exp_pos (a*s)).le, ae_heat a hs m hx cx]
      with ω h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,mul_add,exp_add]
    ring
  unfold pot
  rw [he, pair_dil_right (exp_pos _).le]

lemma d_pot_shift (cx : Capped x) (s : ℝ) (I : Seg L) :
    I.d (pot a (shift x s)) = exp (a*s) * I.d (pot a x) := by
  simp [Seg.d, pot_shift a cx, mul_sub]

lemma d_mass (x : F L) (I : Seg L) :
    I.d (mass a x) = a * I.d (pot a x) := by simp [Seg.d, mass, mul_sub]


lemma d_mass_shift (cx : Capped x) (s : ℝ) (I : Seg L) :
    I.d (mass a (shift x s)) = exp (a*s) * I.d (mass a x) := by
  rw [d_mass, d_mass, d_pot_shift a cx, mul_left_comm]

variable {a : ℝ}

lemma mass_eq {S μ} (hs : MaxFlat S) (m : ScoreLaw S μ) (hx : x ∈ S) (cx : Capped x)
    {U : L} (hu : indic U ∈ S) (ha : a ≠ 0) :
    mass a x U = ∫ ω, ω (indic U) * exp (a * ω x) ∂μ := by
  have h := m.integral_mul hu (heat_mem a hs hx cx)
  rw [one_mul] at h
  unfold mass pot
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_heat a hs m hx cx] with ω e
  rw [e]
  field_simp

lemma int_mass {S μ} (hs : MaxFlat S) (m : ScoreLaw S μ) (hx : x ∈ S) (cx : Capped x)
    {U : L} (hu : indic U ∈ S) (a : ℝ) :
    Integrable (fun ω => ω (indic U) * exp (a * ω x)) μ := by
  exact m.int_two hs hu hx (inCap_ind _).capped cx (f := fun u v => u * exp (a*v))
    (by fun_prop)

lemma d_mass_mono (ha : 0 ≤ a) (cx : Capped x) (cy : Capped y) (h : x ≤ y) (I : Seg L) :
    I.d (mass a x) ≤ I.d (mass a y) := by
  rw [d_mass, d_mass]
  exact mul_le_mul_of_nonneg_left (pot_mono a cx cy h I) ha

lemma d_mass_anti (ha : a ≤ 0) (cx : Capped x) (cy : Capped y) (h : x ≤ y) (I : Seg L) :
    I.d (mass a y) ≤ I.d (mass a x) := by
  rw [d_mass, d_mass]
  exact mul_le_mul_of_nonpos_left (pot_mono a cx cy h I) ha

lemma mass_zero (ha : a ≠ 0) : mass a (0 : F L) = len := by
  ext U
  obtain ⟨S,hs,hx,hu⟩ := exists_maxFlat_pair (0 : F L) (indic U)
  obtain ⟨μ,m⟩ := hs.scores
  rw [mass_eq hs m hx capped_zero hu ha]
  calc
    _ = ∫ ω, ω (indic U) ∂μ := by
      apply integral_congr_ae
      filter_upwards [m.ae_zero] with ω e
      simp [e]
    _ = _ := by rw [m.integral hu, one_mul, len_ind]

lemma d_mass_anchor (ha : a ≠ 0) (t : ℝ) (I : Seg L) :
    I.d (mass a (anchor t)) = exp (a*t) * I.d len := by
  rw [anchor, d_mass_shift _ capped_zero, mass_zero ha]

lemma mass_strict (ha : a ≠ 0) (cx : Capped x) : StrictMono (mass a x) := by
  intro U V huv
  let I : Seg L := Seg.mk huv.le
  have hp (t) : 0 < I.d (mass a (anchor t)) := by
    rw [d_mass_anchor ha]
    exact mul_pos (exp_pos _) (sub_pos.mpr (strictMono_len huv))
  rw [← sub_pos]
  change 0 < I.d (mass a x)
  obtain ⟨l,u,h₁,h₂⟩ := (show Capped x from cx)
  rcases le_total 0 a with h|h
  · exact (hp l).trans_le (d_mass_mono h (capped_anchor _) cx h₁ _)
  · exact (hp u).trans_le (d_mass_anti h cx (capped_anchor _) h₂ _)

lemma mass_bot (a : ℝ) (x : F L) : mass a x ⊥ = 0 := by
  rw [mass, pot, show indic (⊥ : L) = 0 from ind_bot, pair_zero_left, mul_zero]

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Mass ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Dial ===
/-!
# The meter apartment and its Euclidean geometry
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S T : Finset ℕ}

lemma varianceBits_nonneg (a : Vec) : 0 ≤ varianceBits a :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] lemma varianceBits_zero : varianceBits 0 = 0 := by simp [varianceBits]

lemma varianceBits_eq {a : Vec} (h : a.support ⊆ S) :
    varianceBits a = Real.log 2 * ∑ i ∈ S, (a i) ^ 2 :=
  congrArg _ (Finset.sum_subset h fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

lemma varianceBits_smul (s : ℝ) (a : Vec) :
    varianceBits (s • a) = s ^ 2 * varianceBits a := by
  rw [varianceBits_eq Finsupp.support_smul, varianceBits]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_left_comm ..

lemma varianceBits_rename (a : Vec) (e : ℕ ↪ ℕ) :
    varianceBits (a.embDomain e) = varianceBits a := by
  simp [varianceBits]

lemma ones_apply (S : Finset ℕ) (i : ℕ) :
    ones S i = if i ∈ S then 1 else 0 := by
  simp [ones, Finsupp.single_apply]

@[simp] lemma support_ones (S : Finset ℕ) : (ones S).support = S := by
  ext; simp [ones_apply]

@[simp] lemma ones_empty : ones ∅ = 0 := by simp [ones]

@[simp] lemma ones_singleton (i : ℕ) : ones {i} = Finsupp.single i 1 := by simp [ones]

lemma ones_union (h : Disjoint S T) : ones (S ∪ T) = ones S + ones T :=
  Finset.sum_union h

lemma embDomain_ones (S : Finset ℕ) (e : ℕ ↪ ℕ) :
    (ones S).embDomain e = ones (S.map e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    unfold ones at ih ⊢
    rw [Finset.map_insert, Finset.sum_insert hi, Finsupp.embDomain_add, ih,
      Finsupp.embDomain_single, Finset.sum_insert (by simpa)]

lemma varianceBits_ones (S : Finset ℕ) :
    varianceBits (ones S) = S.card * Real.log 2 := by
  simp [varianceBits, ones_apply, mul_comm]

lemma Reg.variance {α : Type*} (q : Reg α) :
    varianceBits (ones q.bits) = Real.log (Nat.card α) := by
  rw [varianceBits_ones,
    q.card_eq,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)
variable {a b : Vec}

@[simp] lemma len_dial (a : Vec) : len (m.dial a) = 0 := by
  rw [← sub_zero (len _), ← len_zero (X := X), ← displ_mean, m.dial_law,
    integral_smul_measure, integral_id_gaussianReal, smul_zero, len_zero]

lemma size_dial_sq (a : Vec) :
    size (m.dial a) ^ 2 = rate X * varianceBits a := by
  simpa only [sub_zero, m.dial_zero, size] using m.dial_dist_sq a 0

lemma pair_dial (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    pair (m.dial a) (m.dial b) =
      rate X * Real.log 2 * ∑ i ∈ S, a i * b i := by
  rw [pair, m.size_dial_sq, m.size_dial_sq, m.dial_dist_sq,
    varianceBits_eq ha, varianceBits_eq hb,
    varianceBits_eq (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma pair_dial_add (a b c : Vec) :
    pair (m.dial (a + b)) (m.dial c) =
      pair (m.dial a) (m.dial c) + pair (m.dial b) (m.dial c) := by
  let S := a.support ∪ b.support ∪ c.support
  have hc : c.support ⊆ S := Finset.subset_union_right
  rw [m.pair_dial (Finsupp.support_add.trans Finset.subset_union_left) hc,
    m.pair_dial (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    m.pair_dial (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul, Finset.sum_add_distrib, mul_add]

lemma pair_dial_smul (s : ℝ) (a b : Vec) :
    pair (m.dial (s • a)) (m.dial b) = s * pair (m.dial a) (m.dial b) := by
  rw [m.pair_dial (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    m.pair_dial Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc s, ← Finset.mul_sum]
  ring

lemma dial_add (a b : Vec) : m.dial (a + b) = cadd (m.dial a) (m.dial b) := by
  have left : pair (m.dial a) (m.dial (a + b)) =
      size (m.dial a) ^ 2 + pair (m.dial a) (m.dial b) := by
    rw [pair_comm, m.pair_dial_add, pair_self, pair_comm]
  have right : pair (m.dial b) (m.dial (a + b)) =
      pair (m.dial a) (m.dial b) + size (m.dial b) ^ 2 := by
    rw [pair_comm, m.pair_dial_add, pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a+b)), m.pair_dial_add, left, right]
  exact le_of_eq (by ring)

lemma dial_smul {s : ℝ} (hs : 0 ≤ s) (a : Vec) : m.dial (s • a) = dil s (m.dial a) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, pair_dil_right hs, m.pair_dial_smul, pair_self, size_dil hs,
    mul_pow, m.size_dial_sq, m.size_dial_sq, varianceBits_smul]
  ring

lemma pair_dial_of_disjoint (h : Disjoint a.support b.support) :
    pair (m.dial a) (m.dial b) = 0 := by
  rw [m.pair_dial Finset.subset_union_left Finset.subset_union_right]
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  by_cases hi : i ∈ a.support
  · exact mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi))
  · exact mul_eq_zero_of_left (Finsupp.notMem_support_iff.mp hi) _

lemma flat_dial : ConeFlat (Set.range m.dial) where
  zero_mem := ⟨0, m.dial_zero⟩
  dil_mem := by
    rintro _ ⟨a,rfl⟩ t
    rcases le_total t 0 with h | h
    · rw [dil_nonpos h]; exact ⟨0, m.dial_zero⟩
    · exact ⟨_, m.dial_smul h a⟩
  cadd_mem := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_, m.dial_add a b⟩
  linear := by
    rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩; rw [← m.dial_add, m.pair_dial_add]

@[simp] lemma len_eval (z : Chamber) : len (m.eval z) = 0 := by simp [eval]

lemma size_eval_sq (z : Chamber) : size (m.eval z) ^ 2 = rate X * varianceBits z.vec := by
  rw [eval, size_gateAct, m.size_dial_sq]

lemma law_eval (z : Chamber) : displ 0 (m.eval z) =
    ENNReal.ofReal (rate X) • gaussianReal 0 (varianceBits z.vec).toNNReal := by
  rw [eval, marginal_gateAct, m.dial_law]

@[simp] lemma eval_one (a : Vec) : m.eval ⟨1,a⟩ = m.dial a :=
  gateAct_one ..

@[simp] lemma eval_zero (g : Gate) : m.eval ⟨g,0⟩ = 0 := by
  change m.act g (m.dial 0) = _
  rw [m.dial_zero, act, gateAct_zero]

lemma act_eval (g : Gate) (z : Chamber) :
    m.act g (m.eval z) = m.eval ⟨g * z.gate, z.vec⟩ :=
  (gateAct_mul ..).symm

lemma dil_eval {s : ℝ} (hs : 0 ≤ s) (z : Chamber) :
    dil s (m.eval z) = m.eval ⟨z.gate, s • z.vec⟩ := by
  simp only [eval, m.dial_smul hs, act, gateAct_dil]

end Meter
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Dial ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.LayeredEq ===
/-!
# Saturating layered inequalities
-/

section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Filter Topology MeasureTheory

lemma frequently_nhdsLE_of_ae {P : ℝ → Prop} (h : ∀ᵐ t, P t) (a) :
    ∃ᶠ t in 𝓝[≤] a, P t := by
  intro hn
  obtain ⟨l,hl,hs⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hn
  simpa only [Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos,
    not_le.mpr hl] using measure_mono_null hs h

variable {X : Type*} [Flags X]

namespace Layered
variable {f g : X → ℝ}

lemma eq (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) = g (ind (cut x t))) : f x = g x :=
  le_antisymm (hf.le hg ht x (fun t => (h t).le)) (hg.le hf ht.symm x (fun t => (h t).ge))

lemma tight (hf : Layered f) (hg : Layered g) (cf : Continuous f) (cg : Continuous g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t)))
    (k : g x ≤ f x) (a) :
    f (ind (cut x a)) = g (ind (cut x a)) := by
  let u (t : ℝ) := ind (cut x t)
  have e : (fun t => g (u t) - f (u t)) =
      layer (fun U => g (ind U) - f (ind U)) x := by
    ext t; simp only [u, layer, ht, sub_self, ite_self, sub_zero]
  have p := hg.sub hf x
  simp only [← e, le_antisymm (hf.le hg ht x h) k, sub_self] at p
  have q := (integral_eq_zero_iff_of_nonneg (fun t => sub_nonneg.mpr (h t)) p.1).mp p.2
  have c : Tendsto u (𝓝[≤] a) (𝓝 (u a)) := continuous_ind.tendsto' _ _ rfl |>.comp (cut_left x a)
  exact tendsto_nhds_unique_of_frequently_eq ((cf.tendsto _).comp c) ((cg.tendsto _).comp c)
    (frequently_nhdsLE_of_ae (q.mono fun _ eq => (sub_eq_zero.mp eq).symm) a)

lemma mul_const (hf : Layered f) (c : ℝ) : Layered (fun x => f x * c) := by
  simpa only [mul_comm _ c] using hf.const_mul c

end Layered

lemma pair_eq_prod (hr : rate X = 1) (x y : X)
    (h : ∀ t, pair (ind (cut x t)) y = len (cut x t) * len y) :
    pair x y = len x * len y :=
  (Layered.pair_left y).eq (Layered.len.mul_const (len y))
    (by simp [ind_top, pair_comm _ y, pair_anchor, len_anchor, hr]) x (by simpa only [len_ind])

lemma pair_eq_prod₂ (hr : rate X = 1) (x y : X)
    (h : ∀ s t, len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t)) :
    pair x y = len x * len y := by
  refine pair_eq_prod hr x y (fun s => ?_)
  rw [pair_comm, mul_comm, ← len_ind]
  exact pair_eq_prod hr _ _ fun t => by rw [pair_ind, len_ind, inf_comm, h, mul_comm]

end OAI.NumberTheory.ShaFiniteness
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.LayeredEq ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Lab ===
/-!
## The game of a family of flags
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

open OAI.NumberTheory.HeckeWeil.AR Real
open scoped BigOperators

/-- Leg parameter: root (none) negative, endpoints positive. -/
@[simp] def α (p : Param) {ι : Type} : Option ι → ℝ
  | none => -(1 / ρ p)
  | some _ => 1 / θ p

section
variable (p : Param) {ι : Type}

lemma α_neg : α p (none : Option ι) < 0 :=
  neg_neg_of_pos (one_div_pos.mpr (ρ_pos p))

lemma α_pos (i : ι) : 0 < α p (some i) :=
  one_div_pos.mpr (θ_pos p)

lemma α_ne (l : Option ι) : α p l ≠ 0 := by
  cases l with
  | none => exact (α_neg p).ne
  | some i => exact (α_pos p i).ne'

end

universe u

/-- A capped flag per leg. -/
structure Lab (p : Param) (ι : Type) (L : Type u) [FlagTheory.{u}] [RankLat L] where
  x : Option ι → F L
  cap (l) : Capped (x l)

namespace Lab

variable {p : Param} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X : Lab p ι L)

def μ (l : Option ι) := mass (α p l) (X.x l)

lemma strict (l) : StrictMono (X.μ l) := mass_strict (α_ne p l) (X.cap l)

lemma nn (l) (I : Seg L) : 0 ≤ I.d (X.μ l) :=
  I.d_nonneg (X.strict l).monotone

lemma μ_bot (l) : X.μ l ⊥ = 0 := mass_bot ..

lemma sub : Submod (X.μ none) := by
  intro U V
  unfold μ mass
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonpos_left (pot_supermod _ _ U V) (α_neg p).le

lemma supermod (i) : Supermod (X.μ (some i)) := by
  intro U V
  unfold μ mass
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (pot_supermod _ _ U V) (α_pos p i).le

def Supported (D : CompleteSublattice L) := ∀ l, Lives D (X.x l)

instance : Zero (Lab p ι L) := ⟨⟨fun _ => 0, fun _ => capped_zero⟩⟩

@[simp] lemma zero_x (l) : (0 : Lab p ι L).x l = 0 := rfl

lemma μ_zero (l) : (0 : Lab p ι L).μ l = len := mass_zero (α_ne p l)

variable [Fintype ι]

def game : Game p L where
  a := X.μ none
  b U := 𝔼 i, X.μ (some i) U
  mono_a := (X.strict _).monotone
  mono_b := fun _ _ h => avg_le fun _ => (X.strict _).monotone h
  sub_a := X.sub
  sup_b U V := by
    simp only [← Finset.expect_add_distrib]
    exact avg_le fun i => X.supermod i U V

lemma game_a : X.game.a = X.μ none := rfl
lemma game_b (U) : X.game.b U = 𝔼 i, X.μ (some i) U := rfl

lemma d_b (I : Seg L) : I.d X.game.b = 𝔼 i, I.d (X.μ (some i)) :=
  (Finset.expect_sub_distrib ..).symm

lemma d_le_b (i : ι) (I : Seg L) : I.d (X.μ (some i)) ≤ N ι * I.d X.game.b := by
  rw [d_b]
  exact single_le_avg (f := fun j => I.d (X.μ (some j))) (fun _ => X.nn _ _) i

lemma projectsCost {D} (h : X.Supported D) (z : ℝ) : ProjectsCost D (X.game.obj z) := by
  have hpot (l) : ProjectsCost D (fun U => -pot (α p l) (X.x l) U) :=
    projectsCost_pair _ (heat_lives _ (h l) (X.cap l))
  have hroot : ProjectsCost D (X.μ none) := by
    have h := (hpot none).mul (neg_nonneg.mpr (α_neg (ι := ι) p).le)
    simpa only [neg_mul_neg] using! h
  have hend (i : ι) : ProjectsCost D (fun U => -X.μ (some i) U) := by
    have h := (hpot (some i)).mul (α_pos p i).le
    simpa only [mul_neg] using! h
  have h := (hroot.mul (exp_pos (K p * z)).le).add (projectsCost_avg hend)
  simpa only [Finset.expect_neg_distrib, ← sub_eq_add_neg] using! h

lemma optimal {D} (h : X.Supported D) {I : Seg L} (ha : I.fst ∈ D) (hb : I.snd ∈ D) (z : ℝ) :
    ∃ U ∈ D, X.game.Opt I z U :=
  X.game.exists_opt_mem I z (X.projectsCost h z) ha hb

lemma zero_a : (0 : Lab p ι L).game.a = len := μ_zero _

variable [Nonempty ι]

lemma zero_b : (0 : Lab p ι L).game.b = len := by
  ext; simp [game_b, μ_zero]

lemma zero_band (I : Seg L) : (0 : Lab p ι L).game.Band I 0 0 :=
  Game.band_zero (zero_a.trans zero_b.symm)

lemma zero_value : (0 : Lab p ι L).game.value ⊤ = total L := by
  rw [Game.value_diag (zero_a.trans zero_b.symm), zero_a]
  simp [Seg.d, Seg.top_fst, Seg.top_snd]

omit [Nonempty ι] in
lemma near (Y : Lab p ι L) (e : ℝ)
    (lo : ∀ l, shift (X.x l) (-e) ≤ Y.x l)
    (hi : ∀ l, Y.x l ≤ shift (X.x l) e) :
    X.game.Near Y.game e := by
  have move (l) (s : ℝ) (I : Seg L) :
      I.d (mass (α p l) (shift (X.x l) s)) = exp (α p l * s) * I.d (X.μ l) :=
    d_mass_shift _ (X.cap l) s I
  constructor
  · intro I
    rw [game_a, game_a, show -e / ρ p = α p (none : Option ι) * e by simp [div_eq_mul_inv]; ring,
      ← move]
    exact d_mass_anti (α_neg p).le (Y.cap _) ((X.cap _).shift _) (hi _) _
  · intro I
    rw [game_a, game_a, show e / ρ p = α p (none : Option ι) * -e by simp [div_eq_mul_inv]; ring,
      ← move]
    exact d_mass_anti (α_neg p).le ((X.cap _).shift _) (Y.cap _) (lo _) _
  · intro I
    rw [d_b, d_b, Finset.mul_expect]
    refine avg_le fun i => ?_
    rw [show -e / θ p = α p (some i) * -e by simp [div_eq_mul_inv]; ring, ← move]
    exact d_mass_mono (α_pos p i).le ((X.cap _).shift _) (Y.cap _) (lo _) _
  · intro I
    rw [d_b, d_b, Finset.mul_expect]
    refine avg_le fun i => ?_
    rw [show e / θ p = α p (some i) * e by simp [div_eq_mul_inv]; ring, ← move]
    exact d_mass_mono (α_pos p i).le (Y.cap _) ((X.cap _).shift _) (hi _) _

lemma exists_band (I : Seg L) : ∃ e : ℝ, X.game.Band I (-e) e := by
  choose l u h using X.cap
  obtain ⟨e, he⟩ := (Set.finite_range (fun i => max (-l i) (u i))).bddAbove
  have hm (i) := max_le_iff.mp (he (Set.mem_range_self i))
  have hn : (0 : Lab p ι L).game.Near X.game e :=
    near 0 _ _ (fun i => (anchor_mono (neg_le.mp (hm i).1)).trans (h i).1)
      (fun i => (h i).2.trans (anchor_mono (hm i).2))
  exact ⟨e, by simpa using (zero_band I).perturb hn⟩

end Lab
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Lab ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
