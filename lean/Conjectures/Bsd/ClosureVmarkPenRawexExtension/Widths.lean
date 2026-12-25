import Mathlib
import Conjectures.Bsd.ClosureVmarkPenRawexExtension.Base

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Width steps and axis descent for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.SeedEcTower

namespace Tower

variable (T : Tower) [T.Laws]

lemma one_at (u : HMat ℕ) : (1 : T.A) ∈ T.H (u-u) := by
  rw [sub_self]; exact T.one_mem

lemma scalar_at (u : HMat ℕ) (a : KB) : algebraMap KB T.A a ∈ T.H (u-u) := by
  rw [sub_self]; exact T.scalar_mem a

lemma comp_mem {u v w s t} (ht : t ∈ T.H (w-v)) (hs : s ∈ T.H (v-u)) :
    t*s ∈ T.H (w-u) := by
  simpa using T.mul_mem ht hs

lemma mul_at {u v w s t} (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (w-v)) :
    s*t ∈ T.H (w-u) := by
  rw [mul_comm]; exact T.comp_mem ht hs

end Tower

variable {T : Tower} {C : Sheet}

lemma Tower.Pencil.left_at {d s t} (h : T.Pencil d s t) (u : HMat ℕ) :
    s ∈ T.H (u+d-u) := by
  rw [add_sub_cancel_left]
  exact h.left

lemma Tower.Pencil.right_at {d s t} (h : T.Pencil d s t) (u : HMat ℕ) :
    t ∈ T.H (u+d-u) := by
  rw [add_sub_cancel_left]
  exact h.right


end Conjectures.Bsd.SeedEcTower

namespace Conjectures.Bsd.TowerUnified.Pen

open HMat

variable {S U : Finset ℕ} {D E : Set (HMat ℕ)} {u v w d : HMat ℕ}

@[simp] theorem mem_all : u ∈ all S ↔ u.Width S := Iff.rfl

theorem Widths.subset_all (h : Widths S D) : D ⊆ all S := fun _ => h.width

theorem Widths.of_subset (h : Widths S D) (hs : E ⊆ D) : Widths S E :=
  ⟨fun he => h.width (hs he)⟩

theorem mem_hull : v ∈ hull S D ↔ v.Width S ∧ ∃ u ∈ D, u ≤ v := Iff.rfl

theorem Widths.subset_hull (h : Widths S D) : D ⊆ hull S D :=
  fun u hu => ⟨h.width hu,u,hu,le_rfl⟩

theorem Domain.add (h : Domain S D) (hu : u ∈ D) (hd : d.Width S) (hd₀ : 0 ≤ d) :
    u+d ∈ D :=
  h.upper hu ((h.width hu).add hd) (le_add_of_nonneg_right hd₀)

theorem Domain.add_step (h : Domain S D) (hu : u ∈ D) (hd : d.On S) (hs : d.Step) :
    u+d ∈ D := h.add hu (hs.width hd) hs.nonneg


theorem Grid.stepRat (h : Grid S D) (hu : u ∈ D) {i} (hi : i ∈ S)
    {q : ℚ} (hq : 0 ≤ q) : u + q • diagId {i} ∈ D := by
  simpa only [Rat.cast_smul_eq_qsmul ℝ] using h.step hu hi hq

theorem domain_all (S : Finset ℕ) : Domain S (all S) where
  width hu := hu
  upper _ hv _ := hv
  lower hu := ⟨1, one_pos, by rw [Rat.cast_smul_eq_qsmul ℝ]; exact Width.sub hu ((Width.diagId S).rat_smul _)⟩


theorem Grid.hull (h : Grid S D) : Domain S (Pen.hull S D) where
  width hu := hu.1
  upper := by
    rintro _ _ ⟨_,u,hu,h'⟩ hv h''
    exact ⟨hv,u,hu,h'.trans h''⟩
  lower := by
    rintro v ⟨hv,u,hu,h'⟩
    obtain ⟨q,hq,hq'⟩ := h.lower hu
    exact ⟨q,hq,by rw [Rat.cast_smul_eq_qsmul ℝ]; exact hv.sub ((Width.diagId _).rat_smul _),_,hq',sub_le_sub h' le_rfl⟩

theorem Grid.add_diag_subset (h : Grid S D) (hu : u ∈ D) (hU : U ⊆ S) {q : ℚ} (hq : 0 ≤ q) :
    u + q • diagId U ∈ D := by
  induction U using Finset.induction_on with
  | empty => simpa using hu
  | @insert i U hi ih =>
    obtain ⟨hiS,hUS⟩ := Finset.insert_subset_iff.mp hU
    have hd : Disjoint U ({i} : Finset ℕ) := Finset.disjoint_singleton_right.mpr hi
    rw [← Finset.union_singleton, diagId_union hd, smul_add, ← add_assoc]
    exact h.stepRat (ih hUS) hiS hq

theorem Grid.add_diag (h : Grid S D) (hu : u ∈ D) {q : ℚ} (hq : 0 ≤ q) :
    u + q • diagId S ∈ D := h.add_diag_subset hu (Finset.Subset.refl S) hq


theorem bound_diag (hu : u.On S) :
    ∃ q : ℚ, 0 < q ∧ u ≤ q • diagId S := by
  obtain ⟨q,hq⟩ := exists_rat_gt ‖u‖
  refine ⟨q, by exact_mod_cast lt_of_le_of_lt (norm_nonneg _) hq, ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact hu.le_norm_smul_diagId.trans (smul_le_smul_of_nonneg_right hq.le (diagId_nonneg _))

theorem Grid.cofinal (h : Grid S D) (hne : D.Nonempty) : Cofinal S D := by
  intro u hu
  obtain ⟨w,hw⟩ := hne
  obtain ⟨q,hq,hq'⟩ := bound_diag (hu.sub (h.width hw)).on
  have hw' := h.add_diag hw hq.le
  refine ⟨_, hw', h.width hw', ?_⟩
  rw [add_comm]
  exact sub_le_iff_le_add.mp hq'


private theorem shrink {S} {d : HMat ℕ} (hon : d.On S) (hd : d.Step)
    {q : ℚ} (hq : 0 < q) :
    ∃ (n : ℕ) (e : HMat ℕ), e.On S ∧ e.Step ∧ e ≤ q • diagId S ∧ n • e = d := by
  obtain ⟨r,hr,h⟩ := bound_diag hon
  obtain ⟨n,hn⟩ := exists_nat_gt (r / q)
  have hn' : (0 : ℚ) < n := (div_pos hr hq).trans hn
  refine ⟨n, (n : ℚ)⁻¹ • d, hon.rat_smul _, hd.rat_smul (inv_nonneg.mpr hn'.le), ?_, ?_⟩
  · calc
      _ ≤ (n : ℚ)⁻¹ • r • diagId S :=
        smul_le_smul_of_nonneg_left h (inv_nonneg.mpr hn'.le)
      _ ≤ q • diagId S := by
        rw [smul_smul]
        exact smul_le_smul_of_nonneg_right
          ((inv_mul_le_iff₀ hn').mpr ((div_lt_iff₀ hq).mp hn).le) (diagId_nonneg _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul]


set_option maxHeartbeats 1600000 in
theorem walkSmall {S : Finset ℕ} {a b : HMat ℕ} (ha : a.Width S) (hb : b.Width S)
      (h : a ≤ b) {q : ℚ} (hq : 0 < q) {P : HMat ℕ → Prop} (base : P a)
      (step : ∀ u d : HMat ℕ, u.Width S → d.On S → d.Step →
        d ≤ q • HMat.diagId S → a ≤ u → u+d ≤ b → P u → P (u+d)) : P b := by
    rw [← add_sub_cancel a b]
    refine (hb.sub ha).step_induction (P := fun u => P (a+u)) (sub_nonneg.mpr h)
      (by simpa) ?_
    intro u d hu hu₀ hd hon le ih
    have wu := ha.add hu
    have lo : a ≤ a+u := le_add_of_nonneg_right hu₀
    rw [← add_assoc]
    have hi : a+u+d ≤ b := by rw [add_assoc]; exact le_sub_iff_add_le'.mp le
    obtain ⟨n,e,he,se,bound',eq⟩ := shrink hon hd hq
    rw [← eq] at hi ⊢
    clear eq
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc] at hi ⊢
      apply step _ _ _ he se bound'
        (lo.trans (le_add_of_nonneg_right (nsmul_nonneg se.nonneg n))) hi
      · exact ih ((le_add_of_nonneg_right se.nonneg).trans hi)
      · apply wu.add
        rw [← Nat.cast_smul_eq_nsmul ℚ]
        exact (se.width he).rat_smul _

variable {P : HMat ℕ → Prop}

/-- Walk from one width up to another. The step rule goes from the
middle to the end of a pencil progression; we can stay in the interval
for these endpoints. -/
theorem Domain.walk_between (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (base : P u)
    (step : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → u ≤ w+d → w+d+d ≤ v →
      P (w+d) → P (w+d+d)) : P v := by
  obtain ⟨q,hq,hl⟩ := h.lower hu
  rw [Rat.cast_smul_eq_qsmul ℝ] at hl
  apply walkSmall (h.width hu) (h.width hv) hle hq base
  intro a d ha hon hs hd ha' hb hP
  have hw : a - d ∈ D :=
    h.upper hl (ha.sub (hs.width hon)) (sub_le_sub ha' hd)
  have hh := step (a-d) hw d hon hs
  rw [sub_add_cancel] at hh
  exact hh ha' hb hP

theorem Domain.walk (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (base : P u)
    (step : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → P (w+d) → P (w+d+d)) : P v :=
  h.walk_between hu hv hle base (fun w hw d hon hs _ _ => step w hw d hon hs)

theorem Domain.walk_down (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (base : P v)
    (step : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → P (w+d) → P w) : P u :=
  h.walk (P := fun a => P a → P u) hu hv hle (fun hP => hP)
    (fun _ hw _ hon hs ih hw' => ih (step _ (h.add_step hw hon hs) _ hon hs hw')) base


theorem Grid.propagate_hull (h : Grid S D) (base : ∀ w ∈ D, P w)
    (step : ∀ w ∈ Pen.hull S D, ∀ d : HMat ℕ,
      d.On S → d.Step → P (w+d) → P (w+d+d)) :
    ∀ w ∈ Pen.hull S D, P w := by
  intro w hw
  obtain ⟨u,hu,hle⟩ := hw.2
  exact h.hull.walk (h.subset_hull hu) hw hle (base u hu) step

namespace Proof
section
variable {S : Finset ℕ} {P : HMat ℕ → Prop}

/-- Axis descent. It suffices to prove `P` for high widths and to
propagate down along uniformly chosen axis steps. -/
theorem axis_descent {a : HMat ℕ} (ha : a.On S)
    (high : ∀ v, a ≤ v → P v)
    (step : ∀ i ∈ S, ∃ q : ℚ, 0 < q ∧ ∀ v, P (v + q • diagId {i}) → P v)
    (u : HMat ℕ) (hu : u.On S) : P u := by
  obtain ⟨r, -, hr⟩ := bound_diag (ha.sub hu)
  suffices aux : ∀ I ⊆ S, ∃ d : HMat ℕ, r • diagId I ≤ d ∧ ∀ v, P (v+d) → P v by
    obtain ⟨d, hd, h⟩ := aux S (Finset.Subset.refl _)
    exact h u (high _ (sub_le_iff_le_add'.mp (hr.trans hd)))
  intro I hIS
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨hiS, hIS⟩ := Finset.insert_subset_iff.mp hIS
    obtain ⟨d, hd, h⟩ := ih hIS
    obtain ⟨q, hq, hq'⟩ := step i hiS
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (r/q)
    refine ⟨d + n • (q • diagId {i}), ?_, ?_⟩
    · rw [← Finset.union_singleton, diagId_union (Finset.disjoint_singleton_right.mpr hi),
        smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      exact add_le_add hd (smul_le_smul_of_nonneg_right ((div_lt_iff₀ hq).mp hn).le (diagId_nonneg _))
    · intro v
      clear hn
      induction n with
      | zero => simpa using h v
      | succ n ih =>
        rw [succ_nsmul, ← add_assoc d, ← add_assoc v]
        exact fun he => ih (hq' _ he)

end

variable {T : Tower} {C : Sheet} {X : C.Ob} {F : Pen T C}
  {D : Set (HMat ℕ)} {u d : HMat ℕ} {s t : T.A}


theorem high_lift [T.Laws] (p : T.Pencil d s t) (hs : d.Step) {v : HMat ℕ}
    (hv : u+d+d+d ≤ v) {f : T.A} (hf : f ∈ T.H (v-u)) :
    ∃ a ∈ T.H (v-(u+d)), ∃ b ∈ T.H (v-(u+d)), f = a*s+b*t := by
  have h : (3 : ℝ) • d ≤ v-u := by
    rw [le_sub_iff_add_le', show (3 : ℝ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul,
      ← add_assoc, ← add_assoc]
    exact hv
  obtain ⟨a,ha,b,hb,rfl⟩ := T.pencil_lift p hs hf ⟨3,by norm_num,h⟩
  rw [← sub_sub]
  exact ⟨a,ha,b,hb,by rw [mul_comm a, mul_comm b]⟩


end Proof
end Conjectures.Bsd.TowerUnified.Pen
