import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Sift
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.WeightBase
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Size

-- We use our GR05 roughness convention and the interval estimate in Sift.
open Finset
open scoped Classical
noncomputable section
namespace AsymG
open Crown

private def lowerR (n : ℕ) (d : ℤ) := max (lo n) ((lo n:ℤ)-d).toNat
private def upperR (n D : ℕ) (d : ℤ) := min (hiB n-D) ((hiB n:ℤ)-d).toNat
private def offsetsR (D : ℕ) (d : ℤ) : Finset ℤ := {0,(D:ℤ),d}

private lemma widthR {n D : ℕ} (hd : 8*D ≤ n) (d : ℤ) :
    (Icc (lowerR n d) (upperR n D d)).card =
    (Icc (lowerR n ((D:ℤ)-d)) (upperR n D ((D:ℤ)-d))).card := by
  simp only [Nat.card_Icc, lowerR, upperR, lo, hiB]
  omega

private lemma densityR (n D : ℕ) (d : ℤ) :
    dens n (offsetsR D d) = dens n (offsetsR D ((D:ℤ)-d)) := by
  unfold dens
  refine prod_congr rfl fun p _ => ?_
  let f := fun x : ZMod p => (D:ZMod p) - x
  have hf : Function.Injective f := (show Function.Involutive f from
    fun x => sub_sub_cancel _ _).injective
  have he : ((offsetsR D d).image fun a : ℤ => (a : ZMod p)).image f =
      (offsetsR D ((D:ℤ)-d)).image fun a : ℤ => (a : ZMod p) := by
    ext x
    simp [offsetsR, f]
    tauto
  rw [← he, card_image_of_injective _ hf]

private lemma cleanR (n D x y : ℕ) (d : ℤ) (hy : (y:ℤ)-x=d) :
    (∀ a ∈ offsetsR D d, ∀ p ∈ (Y n).primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a) ↔
    clean n x ∧ clean n (x+D) ∧ clean n y := by
  have he : (x:ℤ)+d=y := by omega
  simp only [offsetsR, forall_mem_insert, mem_singleton, forall_eq, he, add_zero,
    ← Nat.cast_add, Int.natCast_dvd_natCast, clean]

private lemma modelR (n D : ℕ) (d : ℤ) :
    model n D d = cash n ^ 2 *
      ((sifted n (lowerR n d) (upperR n D d) (offsetsR D d)).card:ℝ) := by
  let P := fun t : ℕ × ℕ => (t.2:ℤ)-t.1=d ∧ clean n t.1 ∧ clean n (t.1+D) ∧ clean n t.2
  let F := ((J n D) ×ˢ (band n)).filter P
  have hcard : F.card = (sifted n (lowerR n d) (upperR n D d) (offsetsR D d)).card := by
    apply card_bij (fun t _ => t.1)
    · rintro ⟨x,y⟩ h
      simp only [F, mem_filter, mem_product, J, band, mem_Icc, P] at h
      refine mem_filter.mpr ⟨mem_Icc.mpr ?_, (cleanR n D x y d h.2.1).mpr h.2.2⟩
      have : 0 < lo n := Nat.succ_pos _
      unfold lowerR upperR
      omega
    · rintro ⟨x,y⟩ h ⟨z,w⟩ h' e
      simp only [F, mem_filter, P] at h h'
      change x = z at e
      simp only [Prod.mk.injEq]
      omega
    · intro x hx
      obtain ⟨hx,ha⟩ := mem_filter.mp hx
      rw [mem_Icc, lowerR, upperR] at hx
      have : 0 < lo n := Nat.succ_pos _
      let y := ((x:ℤ)+d).toNat
      have hy : (y:ℤ)-x=d := by unfold y; omega
      refine ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,
        hy, (cleanR n D x y d hy).mp ha⟩, rfl⟩ <;> omega
  rw [← hcard, mul_comm, ← nsmul_eq_mul, ← sum_const]
  unfold F
  rw [sum_filter, sum_product]
  unfold model corr
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [phi, psi, rough]
  split_ifs <;> simp_all [sq]

private lemma modelApprox {n k : ℕ} (g : Room n) (gb : Bank n k) (D : ℕ) (d : ℤ) :
    |model n D d - cash n ^ 2 *
      (((Icc (lowerR n d) (upperR n D d)).card:ℝ) * dens n (offsetsR D d))| ≤ z n 101 := by
  have hh : (offsetsR D d).card ≤ 3 := by
    unfold offsetsR
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ (card_singleton d).le)))
  have hu : upperR n D d ≤ n := by unfold upperR hiB; omega
  have h := sift gb (lowerR n d) (upperR n D d) hu (offsetsR D d) hh
  have ht := g.tp
  have hl : level n = T n ^ 16 := g.logeq
  have hcost : cash n ^ 2 * T n ^ 101 ≤ level n ^ 20 := calc
    _ ≤ level n ^ 2 * T n ^ 101 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ gb.price.1.le gb.price.2 2) (by positivity)
    _ = T n ^ 133 := by rw [hl, ← pow_mul, ← pow_add]
    _ ≤ T n ^ 320 := pow_le_pow_right₀ g.t1 (by decide)
    _ = _ := by rw [hl, ← pow_mul]
  rw [modelR, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), g.zz,
    le_div_iff₀ (by positivity), mul_comm (cash n ^ 2), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hcost (abs_nonneg _)).trans h

theorem reflect {n D k : ℕ} (g : Room n) (gb : Bank n k) (hd : 8*D ≤ n) (d : ℤ) :
    |model n D d - model n D ((D:ℤ)-d)| ≤ z n 100 := by
  have h₁ := modelApprox g gb D d
  have h₂ := modelApprox g gb D ((D:ℤ)-d)
  rw [widthR hd d, densityR n D d] at h₁
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ T n by linarith [g.big]) (g.zp _).le).trans
    (g.zstep (by decide))

end AsymG
