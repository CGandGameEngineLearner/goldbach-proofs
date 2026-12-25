import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureP03TowerExistence.TowerAlgebra

/- Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   BSD/RADCOM/Pencil/Defs and Domain, Apache-2.0. -/
noncomputable section
open Conjectures.Bsd
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.TowerUnified

namespace Conjectures.Bsd.TowerUnified.Pen
open Conjectures.Bsd.SeedC03.Sheet
variable {T : Tower} {C : Sheet} (F : Pen T C)

structure LexAt (u d : HMat ℕ) (s t : T.A) : Prop where
  mono : (F.col u d s t).Mono
  exact : Exact (F.col u d s t) (F.row u d s t)

abbrev ExAt (u d : HMat ℕ) (s t : T.A) : Prop :=
  ShortExact (F.col u d s t) (F.row u d s t)

structure Linear [C.Linear KB] : Prop where
  map_sca {u} : u ∈ F.dom → ∀ a : KB, F.map u u (algebraMap KB T.A a) = (F.obj u).sca a

structure Lex : Prop extends Domain F.supp F.dom, F.Act where
  lexAt {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → F.LexAt u d s t

structure Ex : Prop extends F.Lex where
  epi {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → (F.row u d s t).Epi

structure RawLex : Prop extends Grid F.supp F.dom, F.Act where
  exists_lex {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • HMat.diagId {i}) s t ∧
    ∀ u, u ∈ F.dom → F.LexAt u (q • HMat.diagId {i}) s t

structure RawEx : Prop extends Grid F.supp F.dom, F.Act where
  exists_ex {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • HMat.diagId {i}) s t ∧
    ∀ u, u ∈ F.dom → F.ExAt u (q • HMat.diagId {i}) s t

def restrictTo (D : Set (HMat ℕ)) : Pen T C :=
  { F with dom := D }

end Conjectures.Bsd.TowerUnified.Pen

namespace Conjectures.Bsd.TowerUnified.Pen

open HMat

variable {S U : Finset ℕ} {D E : Set (HMat ℕ)} {u v w d : HMat ℕ}

theorem Widths.subset_hull (h : Widths S D) : D ⊆ hull S D :=
  fun u hu => ⟨h.width hu,u,hu,le_rfl⟩

theorem Domain.add (h : Domain S D) (hu : u ∈ D) (hd : d.Width S) (hd₀ : 0 ≤ d) :
    u+d ∈ D :=
  h.upper hu ((h.width hu).add hd) (le_add_of_nonneg_right hd₀)

theorem Domain.add_step (h : Domain S D) (hu : u ∈ D) (hd : d.On S) (hs : d.Step) :
    u+d ∈ D := h.add hu (hs.width hd) hs.nonneg

theorem domain_all (S : Finset ℕ) : Domain S (all S) where
  width hu := hu
  upper _ hv _ := hv
  lower hu := ⟨1, one_pos, by rw [Rat.cast_smul_eq_qsmul]; exact Width.sub hu ((Width.diagId S).rat_smul _)⟩

theorem Grid.hull (h : Grid S D) : Domain S (Pen.hull S D) where
  width hu := hu.1
  upper := by
    rintro _ _ ⟨_,u,hu,h'⟩ hv h''
    exact ⟨hv,u,hu,h'.trans h''⟩
  lower := by
    rintro v ⟨hv,u,hu,h'⟩
    obtain ⟨q,hq,hq'⟩ := h.lower hu
    refine ⟨q,hq,?_,_,hq',sub_le_sub h' le_rfl⟩
    rw [Rat.cast_smul_eq_qsmul]
    exact hv.sub ((Width.diagId _).rat_smul _)

theorem Grid.add_diag_subset (h : Grid S D) (hu : u ∈ D) (hU : U ⊆ S) {q : ℚ} (hq : 0 ≤ q) :
    u + q • diagId U ∈ D := by
  induction U using Finset.induction_on with
  | empty => simpa using hu
  | @insert i U hi ih =>
    obtain ⟨hiS,hUS⟩ := Finset.insert_subset_iff.mp hU
    have hd : Disjoint U ({i} : Finset ℕ) := Finset.disjoint_singleton_right.mpr hi
    rw [← Finset.union_singleton, diagId_union hd, smul_add, ← add_assoc]
    simpa only [Rat.cast_smul_eq_qsmul] using h.step (ih hUS) hiS (q := q) hq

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

theorem smallWalk {a b : HMat ℕ} (ha : a.Width S) (hb : b.Width S)
    (hab : a ≤ b) {q : ℚ} (hq : 0 < q) {P : HMat ℕ → Prop} (base : P a)
    (step : ∀ u d : HMat ℕ, u.Width S → d.On S → d.Step →
      d ≤ q • diagId S → a ≤ u → u+d ≤ b → P u → P (u+d)) : P b := by
  suffices h : P (a + (b - a)) by rwa [add_sub_cancel] at h
  apply (hb.sub ha).step_induction (sub_nonneg.mpr hab) (P := fun x => P (a+x))
  · simpa using base
  intro B D hB hp hs hd hu ih
  obtain ⟨r, hr, he⟩ := bound_diag hd
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (r / q)
  have hnq : (0 : ℚ) < n := (div_pos hr hq).trans hn
  let E := (n : ℚ)⁻¹ • D
  have hE := hs.rat_smul (inv_pos.mpr hnq).le
  have hw := (hs.width hd).rat_smul (n : ℚ)⁻¹
  have heq : n • E = D := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ hnq.ne' D
  have hsmall : E ≤ q • diagId S := by
    apply (smul_le_smul_of_nonneg_left he (inv_pos.mpr hnq).le).trans
    rw [smul_smul]
    apply smul_le_smul_of_nonneg_right _ (diagId_nonneg _)
    rw [inv_mul_le_iff₀ hnq]
    exact ((div_lt_iff₀ hq).mp hn).le
  have go (k : ℕ) (hk : a + B + k • E ≤ b) : P (a + B + k • E) := by
    induction k with
    | zero => simpa using ih
    | succ k ik =>
      rw [succ_nsmul, ← add_assoc] at hk ⊢
      exact step _ _ ((ha.add hB).add (hw.nsmul k)) hw.on hE hsmall
        ((le_add_of_nonneg_right hp).trans (le_add_of_nonneg_right (nsmul_nonneg hE.nonneg _)))
        hk (ik ((le_add_of_nonneg_right hE.nonneg).trans hk))
  rw [← add_assoc, ← heq]
  apply go
  rw [heq, add_assoc]
  exact (le_sub_iff_add_le'.mp hu)
section
variable  {P : HMat ℕ → Prop}

theorem Domain.walk_between (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (base : P u)
    (step : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → u ≤ w+d → w+d+d ≤ v →
      P (w+d) → P (w+d+d)) : P v := by
  obtain ⟨q,hq,hl⟩ := h.lower hu
  rw [Rat.cast_smul_eq_qsmul] at hl
  apply smallWalk (h.width hu) (h.width hv) hle hq base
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
  h.walk (P := fun a => P a → P u) hu hv hle (fun x => x)
    (fun _ hw _ hon hs ih hw' => ih (step _ (h.add_step hw hon hs) _ hon hs hw')) base

theorem Grid.propagate_hull (h : Grid S D) (base : ∀ w ∈ D, P w)
    (step : ∀ w ∈ Pen.hull S D, ∀ d : HMat ℕ,
      d.On S → d.Step → P (w+d) → P (w+d+d)) :
    ∀ w ∈ Pen.hull S D, P w := by
  intro w hw
  obtain ⟨u,hu,hle⟩ := hw.2
  exact h.hull.walk (h.subset_hull hu) hw hle (base u hu) step

end

end Conjectures.Bsd.TowerUnified.Pen
