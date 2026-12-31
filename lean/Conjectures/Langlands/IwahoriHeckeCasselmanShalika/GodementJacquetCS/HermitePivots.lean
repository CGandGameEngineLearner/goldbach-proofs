
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.HermiteDVR


/-!
# Successive projections on the coordinate flag

For L = g Oⁿ project the vectors with support through j to coordinate j.
The image is π^m O. We construct its generator by a minimum over integers,
then eliminate the earlier entries from the bottom up.
-/

noncomputable section
open Finset Matrix
namespace LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
open Whittaker
variable {F : Type*} [Field F] {n : ℕ} (D : DVR F)

def through (j : Fin n) (x : Fin n → F) : Prop := ∀ i, j < i → x i = 0

def occurs (g : GroupOf n F) (j : Fin n) (m : ℤ) : Prop :=
  ∃ x, lattice D.O g x ∧ through j x ∧ x j = D.π ^ m

theorem occurs_bdd (g : GroupOf n F) (j : Fin n) :
    ∃ b, ∀ m, D.occurs g j m → b ≤ m := by
  obtain ⟨b,hb⟩ := D.clear (g.val j)
  refine ⟨-b, fun m h => ?_⟩
  obtain ⟨x,hx,_,he⟩ := h
  have hh : D.π ^ b * (g.val *ᵥ g.inv *ᵥ x) j ∈ D.O := by
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact D.O.sum_mem fun i _ => by rw [← mul_assoc]; exact D.O.mul_mem (hb i) (hx i)
  rw [mulVec_mulVec, Units.val_inv, one_mulVec, he, ← zpow_add₀ D.π_ne, D.power_mem] at hh
  omega

theorem occurs_exists (g : GroupOf n F) (j : Fin n) : ∃ m, D.occurs g j m := by
  obtain ⟨b,hb⟩ := D.clear (g.inv.col j)
  refine ⟨b, Pi.single j (D.π ^ b), ?_, fun i hi => by simp [hi.ne'], by simp⟩
  intro i
  rw [mulVec_single]
  change (g.inv.col j) i * D.π ^ b ∈ D.O
  rw [mul_comm]
  exact hb i

structure Pivots (g : GroupOf n F) (m : Fin n → ℤ) : Prop where
  realizes : ∀ j, D.occurs g j (m j)
  bound : ∀ j x, lattice D.O g x → through j x → D.π ^ (-m j) * x j ∈ D.O

theorem pivots_exist (g : GroupOf n F) : ∃ m, D.Pivots g m := by
  obtain ⟨m,hm⟩ := Classical.skolem.mp (fun j =>
    Int.exists_least_of_bdd (D.occurs_bdd g j) (D.occurs_exists g j))
  refine ⟨m, fun j => (hm j).1, ?_⟩
  intro j x hx ht
  by_cases he : x j = 0
  · simp [he]
  obtain ⟨k,u,hk,hu,hu'⟩ := D.factor _ he
  have hne : u ≠ 0 := fun h => he (by simp [hk,h])
  have h : D.occurs g j k :=
    ⟨u⁻¹ • x, lattice_smul hu' hx, fun i hi => by simp [ht i hi],
      by simp [hk, mul_comm (D.π ^ k) u, inv_mul_cancel_left₀ hne]⟩
  have hle := (hm j).2 k h
  rw [hk, ← mul_assoc, ← zpow_add₀ D.π_ne]
  exact D.O.mul_mem ((D.power_mem _).mpr (by omega)) hu

variable {D} {g h : GroupOf n F} {m : Fin n → ℤ}

theorem Pivots.clean (P : D.Pivots g m) (j : Fin n) :
    ∃ x, lattice D.O g x ∧ through j x ∧ x j = D.π ^ (m j) ∧
      ∀ i, i < j → D.reduce (m i) (x i) = x i := by
  have aux (d : ℕ) (hd : d ≤ j.val) :
      ∃ x, lattice D.O g x ∧ through j x ∧ x j = D.π ^ (m j) ∧
        ∀ i, d ≤ i.val → i < j → D.reduce (m i) (x i) = x i := by
    induction hd using Nat.decreasingInduction with
    | self =>
      obtain ⟨x,hx,ht,he⟩ := P.realizes j
      exact ⟨x,hx,ht,he,fun i hi hi' => by omega⟩
    | of_succ d hd ih =>
      obtain ⟨x,hx,ht,he,hr⟩ := ih
      let k : Fin n := ⟨d,by omega⟩
      have hkd : k.val = d := rfl
      obtain ⟨y,hy,hs,hy'⟩ := P.realizes k
      let a := D.π ^ (-m k) * (x k - D.reduce (m k) (x k))
      let z := x - a • y
      have hk : k < j := hd
      have hl (i : Fin n) (hi : k < i) : z i = x i := by simp [z, hs i hi]
      refine ⟨z, lattice_sub hx (lattice_smul (D.reduce_delta _ _) hy),
        fun i hi => (hl i (hk.trans hi)).trans (ht i hi), (hl j hk).trans he, ?_⟩
      intro i hi hi'
      by_cases e : i = k
      · subst i
        have hz : z k = D.reduce (m k) (x k) := by
          simp only [z, a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy']
          rw [mul_right_comm, ← zpow_add₀ D.π_ne, neg_add_cancel, zpow_zero, one_mul,
            sub_sub_cancel]
        rw [hz, D.reduce_fixed]
      · rw [hl i (by omega)]
        exact hr i (by omega) hi'
  obtain ⟨x,hx,ht,he,hr⟩ := aux 0 (Nat.zero_le _)
  exact ⟨x,hx,ht,he,fun i => hr i (Nat.zero_le _)⟩

/-- Integral pivots are enough to generate the whole lattice. -/
theorem Pivots.spans (P : D.Pivots g m)
    (hgen : ∀ i, D.occurs h i (m i)) (sub : ∀ z, lattice D.O h z → lattice D.O g z)
    (x : Fin n → F) (hx : lattice D.O g x) :
    lattice D.O h x := by
  have aux (d : ℕ) (y : Fin n → F) (hy : lattice D.O g y)
      (ht : ∀ i, d ≤ i.val → y i = 0)
      : lattice D.O h y := by
    induction d generalizing y with
    | zero =>
      have he : y = 0 := funext fun i => ht i (Nat.zero_le _)
      simp [he,lattice]
    | succ d ih =>
      by_cases hd : d < n
      · let i : Fin n := ⟨d,hd⟩
        have hid : i.val = d := rfl
        obtain ⟨z,hz,hs,he⟩ := hgen i
        have a := P.bound i y hy (fun j hj => ht j hj)
        have h₁ := lattice_smul a hz
        have h₂ := lattice_sub hy (lattice_smul a (sub z hz))
        have h₃ := ih _ h₂ (by
          intro j hj
          by_cases hij : j = i
          · subst j
            rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he, mul_right_comm,
              ← zpow_add₀ D.π_ne, neg_add_cancel, zpow_zero, one_mul, sub_self]
          · simp [ht j (by omega),hs j (by omega)])
        intro j
        have h₄ := D.O.add_mem (h₃ j) (h₁ j)
        rwa [← Pi.add_apply, ← Matrix.mulVec_add, sub_add_cancel] at h₄
      · exact ih _ hy (fun i hi => by omega)
  exact aux n x hx (fun i hi => by omega)

end LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
