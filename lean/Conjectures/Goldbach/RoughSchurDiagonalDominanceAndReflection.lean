import Mathlib

open scoped BigOperators Matrix
open Finset

private theorem sd_young (a b c : ℝ) : -|c| *(a^2+b^2) ≤ 2*(a*c*b) := by
  have h := neg_abs_le (a*c*b)
  rw [abs_mul, abs_mul] at h
  have h₁ : 0 ≤ (|a|-|b|)^2 := sq_nonneg _
  rw [sub_sq, sq_abs, sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (show 2*|a| *|b| ≤ a^2+b^2 by linarith) (abs_nonneg c)
  linarith only [h,h₂]

private theorem sd_diagonal (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (k : ℝ)
    (hs : A.IsSymm) (h : ∀ i : Fin m, (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i-k)
    (v : Fin m → ℝ) :
    k*(∑ i : Fin m, (v i)^2) ≤ ∑ i : Fin m, ∑ j : Fin m, v i*A i j*v j := by
  classical
  let X := fun (i j : Fin m) => if j=i then (0:ℝ) else v i*A i j*v j
  let Y := fun (i j : Fin m) => if j=i then (0:ℝ) else |A i j| *(v i)^2
  have hsym (i j : Fin m) : (if j=i then (0:ℝ) else |A i j| *(v j)^2) = Y j i := by
    by_cases he : j=i
    · simp [Y,he]
    · simp [Y,he,Ne.symm he,hs.apply i j]
  have hpt (i j : Fin m) : -(Y i j+Y j i) ≤ 2*X i j := by
    by_cases he : j=i
    · simp [X,Y,he]
    · rw [← hsym i j]
      simp only [X,Y,he,if_false]
      calc
        _ = -|A i j| *((v i)^2+(v j)^2) := by ring
        _ ≤ _ := sd_young _ _ _
  have hm := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpt i j))
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hm
  have hswap : (∑ i : Fin m, ∑ j : Fin m, Y j i) = ∑ i : Fin m, ∑ j : Fin m, Y i j := Finset.sum_comm
  rw [hswap] at hm
  have hy (i : Fin m) : (∑ j : Fin m, Y i j) = (∑ j ∈ Finset.univ.erase i, |A i j|)*(v i)^2 := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => Y i j) (Finset.mem_univ i)]
    simp only [Y,if_pos rfl, add_zero,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  have hrows : (∑ i : Fin m, ∑ j : Fin m, Y i j) ≤ ∑ i : Fin m, (A i i-k)*(v i)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    rw [hy]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  have hsplit (i : Fin m) : (∑ j : Fin m, v i*A i j*v j) = (∑ j : Fin m, X i j) + A i i*(v i)^2 := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => X i j) (Finset.mem_univ i),
        ← Finset.sum_erase_add Finset.univ (fun j => v i*A i j*v j) (Finset.mem_univ i)]
    have he : (∑ j ∈ Finset.univ.erase i, X i j) = ∑ j ∈ Finset.univ.erase i, v i*A i j*v j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [X,(Finset.mem_erase.mp hj).1]
    simp only [X,if_pos rfl,add_zero] at *
    rw [he]
    ring
  have hrhs : (∑ i : Fin m, ∑ j : Fin m, v i*A i j*v j) =
      (∑ i : Fin m, ∑ j : Fin m, X i j) + ∑ i : Fin m, A i i*(v i)^2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hsplit i)
  rw [hrhs]
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at hrows
  linarith only [hm,hrows]


open scoped BigOperators Matrix
open Finset

private theorem sd_psd_of_q (I : Type*) [Fintype I] (A : Matrix I I ℝ)
    (hs : A.IsSymm) (h : ∀ v : I → ℝ, 0 ≤ ∑ i, ∑ j, v i*A i j*v j) :
    A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simpa [Matrix.conjTranspose_apply] using hs.apply i j
  · intro v
    simpa only [dotProduct,Matrix.mulVec,star_trivial, Finset.mul_sum, mul_assoc] using h v

private theorem sd_q_of_psd (I : Type*) [Fintype I] (A : Matrix I I ℝ)
    (h : A.PosSemidef) (v : I → ℝ) :
    0 ≤ ∑ i, ∑ j, v i*A i j*v j := by
  simpa only [dotProduct,Matrix.mulVec,star_trivial, Finset.mul_sum, mul_assoc] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 v

private theorem sd_schur (n : ℕ) (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hp : P.IsSymm) (hq : Q.IsSymm)
    (hP : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i*P i j*v j)
    (hQ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i*Q i j*v j)
    (v : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, v i*(P i j*Q i j)*v j := by
  exact sd_q_of_psd _ _ ((sd_psd_of_q _ P hp hP).hadamard (sd_psd_of_q _ Q hq hQ)) v

private theorem sd_K_psd (d l : ℕ) (a : ℝ) (ha : 0 ≤ a) (S : Finset (Fin d)) :
    (Matrix.of (fun f g : Fin d → Fin l => ∏ x ∈ S, (if f x=g x then a else 0))).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin d → Fin l => (1:ℝ))
    convert h using 1
    ext f g
    simp [Matrix.vecMulVec_apply]
  | insert x S hx ih =>
    have hI : (1 : Matrix (Fin l) (Fin l) ℝ).PosSemidef := Matrix.PosSemidef.one
    have hJ := (hI.submatrix (fun f : Fin d → Fin l => f x)).smul ha
    have hV : (Matrix.of (fun f g : Fin d → Fin l => if f x=g x then a else 0)).PosSemidef := by
      convert hJ using 1
      ext f g
      by_cases he : f x=g x <;> simp [Matrix.one_apply,he,Matrix.submatrix]
    convert hV.hadamard ih using 1
    ext f g
    simp [Finset.prod_insert hx,Matrix.hadamard_apply]

private theorem sd_kernel (d l : ℕ) (k : ℝ) (Q : Matrix (Fin d → Fin l) (Fin d → Fin l) ℝ)
    (hk : 0<k) (hs : Q.IsSymm)
    (hQ : ∀ v : (Fin d → Fin l) → ℝ, 0 ≤ ∑ f, ∑ g, v f*Q f g*v g)
    (hdiag : ∀ f : Fin d → Fin l, 1 ≤ Q f f) :
    let Md : Matrix (Fin d → Fin l) (Fin d → Fin l) ℝ :=
      fun f g => ∏ x : Fin d, (1+if f x=g x then Real.exp k-1 else 0)
    ∀ v : (Fin d → Fin l) → ℝ, (Real.exp k-1)^d*(∑ f,(v f)^2) ≤ ∑ f, ∑ g, v f*(Q f g*Md f g)*v g := by
  classical
  dsimp only
  intro v
  let a := Real.exp k-1
  have ha : 0 ≤ a := by
    dsimp [a]
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr hk.le
  let K := fun (S : Finset (Fin d)) => Matrix.of (fun f g : Fin d → Fin l => ∏ x ∈ S, (if f x=g x then a else 0))
  let T := (Finset.univ : Finset (Fin d)).powerset
  let H := fun (S : Finset (Fin d)) => ∑ f : Fin d → Fin l, ∑ g : Fin d → Fin l, v f*(Q f g*K S f g)*v g
  have hpsd := sd_psd_of_q _ Q hs hQ
  have hH (S : Finset (Fin d)) : 0 ≤ H S :=
    sd_q_of_psd _ _ (hpsd.hadamard (sd_K_psd d l a ha S)) v
  have hK (f g : Fin d → Fin l) :
      (∏ x : Fin d, (1 + if f x=g x then a else 0)) = ∑ S ∈ T, K S f g := by
    unfold K T
    simp only [Matrix.of_apply]
    calc
      _ = ∏ x : Fin d, ((if f x=g x then a else 0)+1) := by
        apply Finset.prod_congr rfl
        intro x hx
        ring
      _ = _ := by rw [Finset.prod_add]; simp
  have hEq : (∑ f : Fin d → Fin l, ∑ g : Fin d → Fin l,
      v f*(Q f g*∏ x : Fin d, (1+if f x=g x then a else 0))*v g) = ∑ S ∈ T, H S := by
    simp only [hK, Finset.mul_sum,Finset.sum_mul]
    unfold H
    calc
      _ = ∑ f : Fin d → Fin l, ∑ S ∈ T, ∑ g : Fin d → Fin l, v f * (Q f g * K S f g) * v g := by
        apply Finset.sum_congr rfl
        intro f hf
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hFull (f g : Fin d → Fin l) : K Finset.univ f g = if f=g then a^d else 0 := by
    by_cases hg : f=g
    · subst g
      simp [K,Finset.prod_const]
    · have hex : ∃ x, f x ≠ g x := by
        by_contra! h
        exact hg (funext h)
      obtain ⟨x,hx⟩ := hex
      simp only [K,Matrix.of_apply,hg,ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)
  have hHU : H (Finset.univ : Finset (Fin d)) = ∑ f : Fin d → Fin l, a^d*(Q f f)*(v f)^2 := by
    unfold H
    apply Finset.sum_congr rfl
    intro f hf
    simp only [hFull]
    rw [← Finset.sum_erase_add Finset.univ (fun g => v f*(Q f g*(if f=g then a^d else 0))*v g) (Finset.mem_univ f)]
    have hz : (∑ g ∈ Finset.univ.erase f, v f*(Q f g*(if f=g then a^d else 0))*v g)=0 := by
      apply Finset.sum_eq_zero
      intro g hg
      simp [Ne.symm (Finset.mem_erase.mp hg).1]
    rw [hz]
    simp
    ring
  have hmono : a^d * (∑ f : Fin d → Fin l,(v f)^2) ≤ H Finset.univ := by
    rw [hHU,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f hf
    have hp := mul_le_mul_of_nonneg_left (hdiag f) (pow_nonneg ha d)
    simpa using mul_le_mul_of_nonneg_right hp (sq_nonneg (v f))
  have hSum : H (Finset.univ : Finset (Fin d)) ≤ ∑ S ∈ T,H S := by
    apply Finset.single_le_sum (f:=H) (fun S _ => hH S)
    exact Finset.mem_powerset.mpr (subset_refl _)
  change a^d * _ ≤ ∑ f, ∑ g, v f*(Q f g*∏ x : Fin d, (1+if f x=g x then a else 0))*v g
  rw [hEq]
  exact hmono.trans hSum


open scoped BigOperators Matrix
open Finset

private theorem sd_reflection (w t : ℕ) (b : Fin w) (ps : ℝ) (Q : Finset (Fin w) → ℝ)
    (hp : 0 ≤ ps)
    (h₁ : ∀ S : Finset (Fin w), b ∉ S → S.card ≤ t → 0 ≤ Q S + ps * Q (insert b S))
    (h₂ : ∀ S : Finset (Fin w), b ∉ S → S.card = t+1 → 0 ≤ Q S) :
    0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin w) => S.card ≤ t+1), ps ^ S.card * Q S := by
  classical
  let A := (Finset.univ : Finset (Finset (Fin w))).filter (fun S => b ∉ S ∧ S.card ≤ t)
  let B := (Finset.univ : Finset (Finset (Fin w))).filter (fun S => b ∉ S ∧ S.card = t+1)
  let C := A.image (insert b)
  let W := (Finset.univ : Finset (Finset (Fin w))).filter (fun S => S.card ≤ t+1)
  let f := fun (S : Finset (Fin w)) => ps ^ S.card * Q S
  have hA (S : Finset (Fin w)) : S ∈ A ↔ b ∉ S ∧ S.card ≤ t := by simp [A]
  have hB (S : Finset (Fin w)) : S ∈ B ↔ b ∉ S ∧ S.card = t+1 := by simp [B]
  have hC (S : Finset (Fin w)) : S ∈ C ↔ b ∈ S ∧ S.card ≤ t+1 := by
    constructor
    · intro h
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp h
      have hU' := (hA U).mp hU
      rw [Finset.card_insert_of_notMem hU'.1]
      exact ⟨Finset.mem_insert_self _ _, by omega⟩
    · rintro ⟨hb, hc⟩
      apply Finset.mem_image.mpr
      refine ⟨S.erase b, (hA _).mpr ⟨Finset.notMem_erase _ _, ?_⟩, Finset.insert_erase hb⟩
      have hc' := Finset.card_erase_of_mem hb
      have hp' := Finset.card_pos.mpr ⟨b,hb⟩
      omega
  have hdisAC : Disjoint A C := Finset.disjoint_left.mpr (by
    intro S hS hT
    exact (hA S).mp hS |>.1 ((hC S).mp hT).1)
  have hdisABC : Disjoint (A ∪ C) B := Finset.disjoint_left.mpr (by
    intro S hS hT
    rcases Finset.mem_union.mp hS with hS | hS
    · have h := (hA S).mp hS
      have k := (hB S).mp hT
      omega
    · exact (hB S).mp hT |>.1 ((hC S).mp hS).1)
  have hW : W = (A ∪ C) ∪ B := by
    ext S
    simp only [W, Finset.mem_filter, Finset.mem_univ,true_and, Finset.mem_union,hA,hB,hC]
    by_cases hb : b ∈ S <;> simp [hb] <;> omega
  have hCI : (∑ S ∈ C, f S) = ∑ S ∈ A, f (insert b S) := by
    unfold C
    apply Finset.sum_image
    intro x hx y hy he
    have hxx := (hA x).mp hx
    have hyy := (hA y).mp hy
    have h := congrArg (fun S : Finset (Fin w) => S.erase b) he
    simpa [hxx.1,hyy.1] using h
  change 0 ≤ ∑ S ∈ W, f S
  rw [hW, Finset.sum_union hdisABC, Finset.sum_union hdisAC, hCI, ← Finset.sum_add_distrib]
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro S hS
    have h := (hA S).mp hS
    change 0 ≤ ps ^ S.card * Q S + ps ^ (insert b S).card * Q (insert b S)
    rw [Finset.card_insert_of_notMem h.1, pow_succ]
    calc
      _ = ps ^ S.card * (Q S + ps * Q (insert b S)) := by ring
      _ ≥ 0 := mul_nonneg (pow_nonneg hp _) (h₁ S h.1 h.2)
  · apply Finset.sum_nonneg
    intro S hS
    have h := (hB S).mp hS
    exact mul_nonneg (pow_nonneg hp _) (h₂ S h.1 h.2)

private theorem sd_gap (L : ℕ) (dg : ℝ) (hL : 1 ≤ L) (hdg : 0 < dg) :
    let dn : ℝ := dg / (10*(L:ℝ)^2)
    (L:ℝ)^2 * dn = dg / 10 ∧ dg - (L:ℝ)^2*dn = (9/10:ℝ)*dg ∧ 0<(9/10:ℝ)*dg := by
  dsimp only
  have h : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have he : (L:ℝ)^2*(dg/(10*(L:ℝ)^2))=dg/10 := by field_simp [h]
  rw [he]
  refine ⟨rfl, by ring, by positivity⟩

theorem Conjectures.Goldbach.RoughSchurDiagonalDominanceAndReflection : (by
  classical
  exact
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ),
      A.IsSymm → (∀ i : Fin m, (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i - κ) →
      ∀ v : Fin m → ℝ, κ * (∑ i : Fin m, (v i) ^ 2) ≤ ∑ i : Fin m, ∑ j : Fin m, v i * A i j * v j) ∧
    ((∀ (n : ℕ) (P Q : Matrix (Fin n) (Fin n) ℝ),
        P.IsSymm → Q.IsSymm →
        (∀ v : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * P i j * v j) →
        (∀ v : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j) →
        ∀ v : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * (P i j * Q i j) * v j) ∧
      (∀ (d l : ℕ) (κ : ℝ) (Q : Matrix (Fin d → Fin l) (Fin d → Fin l) ℝ),
        0 < κ → Q.IsSymm →
        (∀ v : (Fin d → Fin l) → ℝ, 0 ≤ ∑ f, ∑ g, v f * Q f g * v g) →
        (∀ f : Fin d → Fin l, 1 ≤ Q f f) →
        let Md : Matrix (Fin d → Fin l) (Fin d → Fin l) ℝ :=
          fun f g => ∏ x : Fin d, (1 + if f x = g x then Real.exp κ - 1 else 0)
        ∀ v : (Fin d → Fin l) → ℝ,
          (Real.exp κ - 1) ^ d * (∑ f, (v f) ^ 2) ≤ ∑ f, ∑ g, v f * (Q f g * Md f g) * v g)) ∧
    (∀ (w t : ℕ) (b : Fin w) (ps : ℝ) (Q : Finset (Fin w) → ℝ),
      0 ≤ ps →
      (∀ S : Finset (Fin w), b ∉ S → S.card ≤ t → 0 ≤ Q S + ps * Q (insert b S)) →
      (∀ S : Finset (Fin w), b ∉ S → S.card = t + 1 → 0 ≤ Q S) →
      0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin w) => S.card ≤ t + 1), ps ^ S.card * Q S) ∧
    (∀ (L : ℕ) (Δg : ℝ), 1 ≤ L → 0 < Δg →
      let Δnext : ℝ := Δg / (10 * (L : ℝ) ^ 2)
      (L : ℝ) ^ 2 * Δnext = Δg / 10 ∧
      Δg - (L : ℝ) ^ 2 * Δnext = (9 / 10 : ℝ) * Δg ∧
      0 < (9 / 10 : ℝ) * Δg)) := by
  classical
  exact ⟨sd_diagonal, ⟨sd_schur, sd_kernel⟩, sd_reflection, sd_gap⟩
