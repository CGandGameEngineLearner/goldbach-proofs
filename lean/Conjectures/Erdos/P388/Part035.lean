import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.TailCuts
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.ScaleLogs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.MatrixApprox.Tensor
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.PolyAction.Defs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.RankStack
section FileRankStack
section
noncomputable section

namespace Consecutive.Rank

open Finset OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (exp)
open scoped Kronecker

variable {I X Y F R Z : Type} [Field F] {n : ℕ}

def tagged (W : I → Matrix R Z F) (A : I → Matrix Y X F) :
    Matrix (I × Y × R) (X × Z) F :=
  vcat fun i => A i ⊗ₖ W i

theorem tagged_sum {K : Type} (W : I → Matrix R Z F) (s : Finset K)
    (A : I → K → Matrix Y X F) :
    tagged W (fun i => ∑ t ∈ s, A i t) = ∑ t ∈ s, tagged W (fun i => A i t) := by
  ext ⟨i,y,r⟩ ⟨x,z⟩
  simp [tagged, vcat, Matrix.sum_apply, Finset.sum_mul]

variable [Fintype X] [Fintype Y]

private theorem rank_vcat [Fintype I] {A : I → Matrix Y X F} {r : ℝ}
    (h : ∀ i, LowRank r (A i)) :
    LowRank (Fintype.card I * r) (vcat A) := by
  classical
  let D : Matrix (X × I) X F := .of fun p x => if p.1 = x then 1 else 0
  have hv : vcat A = (Matrix.blockDiagonal A * D).submatrix Prod.swap id := by
    ext ⟨i, y⟩ x
    simp [vcat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, D]
  rw [hv]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    ((LowRank.blockDiagonal (r := fun _ => r) h).mul_right D).submatrix Prod.swap id

variable [Fintype I] [Fintype R] [Fintype Z]
variable {W : I → Matrix R Z F} {r t : ℝ} {A : I → Matrix Y X F}

theorem tag_shared (h : LowRank r (vcat A)) (hW : LowRank t (vcat W)) :
    LowRank (r*t) (tagged W A) := by
  have he : tagged W A = (vcat A ⊗ₖ vcat W).submatrix
      (fun p => ((p.1,p.2.1),p.1,p.2.2)) id := by
    ext ⟨i,y,z⟩ ⟨x,t⟩
    rfl
  rw [he]
  exact (h.kronecker hW).submatrix _ _

theorem tag_each (h : ∀ i, LowRank r (A i)) (hW : ∀ i, LowRank t (W i)) :
    LowRank (card I * (r*t)) (tagged W A) :=
  rank_vcat (fun i => (h i).kronecker (hW i))

variable {d e u v : ℝ} {J K : Finset (Fin n)}

omit [Fintype I] [Fintype R] [Fintype Z] in
theorem rank_channels {A : Fin n → Matrix Y X F} {t : Fin n → ℝ}
    (h : ∀ j, LowRank (exp (t j) * card X) (A j)) :
    LowRank (exp (∑ j, t j) * (card X : ℝ) ^ n) (piKronecker A) := by
  simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Real.exp_sum] using LowRank.piKronecker h

omit [Fintype R] [Fintype Z] in
theorem rank_channels_stack {A : I → Fin n → Matrix Y X F}
    (h : ∀ j ∈ J, LowRank (exp d * card X) (vcat fun i => A i j)) :
    LowRank (exp (J.card * d) * (card X : ℝ) ^ n)
      (vcat fun i => piKronecker (A i)) := by
  have hc (j) : LowRank (exp (if j ∈ J then d else 0) * card X)
      (vcat fun i => A i j) := by
    split
    · exact h _ ‹_›
    · rw [Real.exp_zero, one_mul]; exact .width _
  have hprod := rank_channels (t := fun j => if j ∈ J then d else 0) hc
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at hprod
  have he : (vcat fun i => piKronecker (A i)) =
      (piKronecker fun j => vcat fun i => A i j).submatrix
        (fun p j => (p.1,p.2 j)) id := by
    ext ⟨i,r⟩ z
    rfl
  rw [he]
  exact hprod.submatrix _ _

omit [Fintype I] [Fintype R] [Fintype Z] in
theorem rank_channels_pair {A : Fin n → Matrix Y X F} (hd : Disjoint J K)
    (h : ∀ j ∈ J, LowRank (exp d * card X) (A j))
    (g : ∀ j ∈ K, LowRank (exp e * card X) (A j)) :
    LowRank (exp (J.card * d + K.card * e) * (card X : ℝ) ^ n)
      (piKronecker A) := by
  let w j := (if j ∈ J then d else 0) + (if j ∈ K then e else 0)
  have hp (j) : LowRank (exp (w j) * card X) (A j) := by
    by_cases hj : j ∈ J
    · simpa [w, hj, disjoint_left.mp hd hj] using h j hj
    by_cases hk : j ∈ K
    · simpa [w, hj, hk] using g j hk
    simpa [w,hj,hk] using LowRank.width (A j)
  simpa [w,sum_add_distrib,sum_ite_mem] using rank_channels hp

theorem rank_pattern {A : I → Fin n → Matrix Y X F}
    (hd : Disjoint J K)
    (h : ∀ j ∈ J, LowRank (exp d * card X) (vcat fun i => A i j))
    (g : ∀ i, ∀ j ∈ K, LowRank (exp e * card X) (A i j))
    (hw : LowRank u (vcat W)) (hw' : ∀ i, LowRank v (W i)) :
    LowRank (exp (J.card * d) * (card X : ℝ)^n *
       min u ((card I : ℝ)*exp (K.card * e)*v))
      (tagged W fun i => piKronecker (A i)) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · exact tag_shared (rank_channels_stack h) hw
  · have hk (i) : LowRank (exp (J.card*d + K.card*e) * (card X : ℝ)^n)
        (piKronecker (A i)) :=
      rank_channels_pair hd (fun j hj => (h j hj).submatrix (fun y => (i,y)) id) (g i)
    apply (tag_each hk hw').mono
    rw [Real.exp_add]
    exact le_of_eq (by ring)

end Consecutive.Rank
end
end
end FileRankStack

-- Runs.RankTail
section FileRankTail
section
noncomputable section

namespace Consecutive.Rank

open Finset OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (exp)

variable {I X Y F R Z : Type} [Field F] {n : ℕ}

theorem sum_patterns (n : ℕ) :
    (∑ J : Finset (Fin n), (2 : ℝ) ^ J.card) = 3 ^ n := by
  have h := prod_one_add (f := fun _ : Fin n => (2 : ℝ)) univ
  simpa [show (1 : ℝ) + 2 = 3 by norm_num] using h.symm

theorem expand {J : Finset (Fin n)} (P Q : Fin n → Matrix Y X F)
    (h : ∀ j ∉ J, P j = 0) :
    piKronecker (P + Q) = ∑ K ∈ J.powerset, piKronecker (K.piecewise P Q) := by
  classical
  refine (piKroneckerMulti.map_add_univ P Q).trans ?_
  symm
  refine sum_subset (subset_univ _) ?_
  intro K _ hk
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (mt mem_powerset.mpr hk)
  exact piKronecker_eq_zero _ (i := j) (by simp [hj,h j hj'])

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype R] [Fintype Z]
variable {W : I → Matrix R Z F} {r d e u v β lam κ B : ℝ}
variable {J K : Finset (Fin n)}

theorem pattern_bound {A : I → Fin n → Matrix Y X F}
    (hd : d ≤ 0) (he : e ≤ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcost : card I * exp (r * e) * v ≤ exp (r * d) * u)
    (hcount : 2*r ≤ J.card) (hK : K ⊆ J)
    (h : ∀ j ∈ J \ K, LowRank (exp d * card X) (vcat fun i => A i j))
    (g : ∀ i, ∀ j ∈ K, LowRank (exp e * card X) (A i j))
    (hw : LowRank u (vcat W)) (hw' : ∀ i, LowRank v (W i)) :
    LowRank (exp (r*d) * (card X : ℝ)^n * u)
      (tagged W fun i => piKronecker (A i)) := by
  have hdis : Disjoint (J \ K) K := sdiff_disjoint
  apply (rank_pattern hdis h g hw hw').mono
  by_cases hsize : r ≤ K.card
  · have hl : exp ((J \ K).card*d) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd)
    have ht : exp (K.card * e) ≤ exp (r*e) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hsize he)
    calc
      _ ≤ 1 * (card X : ℝ)^n * (card I * exp (r * e) * v) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity))
          ((min_le_right ..).trans (by gcongr)) (le_min hu (by positivity)) (by positivity)
      _ ≤ 1 * (card X : ℝ)^n * (exp (r*d)*u) := by gcongr
      _ = _ := by ring
  · have hc : ((J \ K).card : ℝ) + K.card = J.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hK
    have sm : exp ((J \ K).card*d) ≤ exp (r*d) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) hd)
    exact mul_le_mul (mul_le_mul_of_nonneg_right sm (by positivity))
      (min_le_left ..) (le_min hu (by positivity)) (by positivity)

theorem rank_outer {Δ : I → Fin n → Matrix Y X F} (Q : I → Fin n → Matrix Y X F)
    (hs : HasSplit lam κ B Δ)
    (hd : -lam * B ≤ 0) (he : -κ * B ≤ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcost : card I * exp (r * (-κ * B)) * v ≤ exp (r * (-lam * B)) * u)
    (hcount : 2*r ≤ J.card)
    (hw : LowRank u (vcat W)) (hw' : ∀ i, LowRank v (W i)) :
    LowRank (2^J.card * (exp (r*(-lam * B)) * (card X : ℝ)^n * u))
      (tagged W fun i => piKronecker (J.piecewise (Δ i) (Q i))) := by
  choose E E' hΔ hE hE' using hs
  let C i := J.piecewise (fun j => E j i) (Q i)
  let T i := J.piecewise (fun j => E' j i) (0 : Fin n → Matrix Y X F)
  have eqn (i : I) : piKronecker (J.piecewise (Δ i) (Q i)) =
      ∑ K ∈ J.powerset, piKronecker (K.piecewise (T i) (C i)) := by
    have : J.piecewise (Δ i) (Q i) = T i + C i := by
      funext j
      by_cases hj : j ∈ J <;> simp [hj, C, T, hΔ, add_comm]
    rw [this]
    exact expand _ _ (fun j hj => by simp [T,hj])
  rw [funext eqn, tagged_sum]
  set c := exp (r*(-lam * B)) * (card X : ℝ)^n * u
  suffices h : ∀ K ∈ J.powerset, LowRank c
      (tagged W fun i => piKronecker (K.piecewise (T i) (C i))) by
    simpa only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow,
      Nat.cast_ofNat] using LowRank.finset_sum (r := fun _ => c) h
  intro K hK
  refine pattern_bound hd he hu hv hcost hcount (mem_powerset.mp hK) ?_ ?_ hw hw'
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    simpa [hj,hj',C] using hE j
  · intro i j hj
    simpa [hj,mem_powerset.mp hK hj,T] using hE' j i

theorem rank_tail (P Q : I → Fin n → Matrix Y X F)
    (hs : HasSplit lam κ B (fun i j => P i j - Q i j))
    (hd : -lam * B ≤ 0) (he : -κ * B ≤ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcost : card I * exp (r * (-κ * B)) * v ≤ exp (r * (-lam * B)) * u)
    (hr : 2*r ≤ β*n)
    (hw : LowRank u (vcat W)) (hw' : ∀ i, LowRank v (W i)) :
    LowRank (3^n * (exp (r*(-lam * B)) * (card X : ℝ)^n * u))
      (tagged W fun i => tail β (P i) (Q i)) := by
  unfold tail
  rw [tagged_sum]
  let c := exp (r*(-lam * B)) * (card X : ℝ)^n * u
  refine (LowRank.finset_sum (r := fun J => 2^J.card * c) (fun J hj =>
    rank_outer Q hs hd he hu hv hcost (hr.trans (mem_filter.mp hj).2.le) hw hw')).mono ?_
  rw [← Finset.sum_mul, ← sum_patterns]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
    (by unfold c; positivity)

end Consecutive.Rank
end
end
end FileRankTail

-- Runs.RankCut
section FileRankCut
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (exp)
open scoped Kronecker

variable {I D b V A C F T Z : Type} [Field F] {n : ℕ}

abbrev Right (n : ℕ) (I D V T : Type) := I × (Fin n → D) × (Fin n → V) × T
abbrev Left (n : ℕ) (D b Z : Type) := (Fin n → D) × (Fin n → b) × Z

def cut (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    (W : I → Matrix T Z F) :
    Matrix (Right n I D V T) (Left n D b Z) F :=
  Matrix.of fun ⟨i,y,v,t⟩ ⟨x,a,z⟩ =>
    tailTensor β m l R f g (a,x,(i,y),v) * W i t z

variable [Fintype I] [Fintype D] [Fintype b] [Fintype V] [Fintype T] [Fintype Z]

theorem rank_cut {β lam κ B r u v : ℝ}
    {m : D → A} {l : D → C} {R : I → Fin n → Matrix D D F}
    {f : A → Matrix V b F} {g : I → Fin n → C → Matrix V b F}
    {W : I → Matrix T Z F}
    (hs : HasSplit lam κ B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j)))
    (hd : -lam * B ≤ 0) (he : -κ * B ≤ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcost : card I * exp (r * (-κ * B)) * v ≤ exp (r * (-lam * B)) * u)
    (hr : 2*r ≤ β*n)
    (hw : LowRank u (vcat W)) (hw' : ∀ i, LowRank v (W i)) :
    LowRank (3^n * (exp (r*(-lam * B)) * (card (D × b) : ℝ)^n * u))
      (cut β m l R f g W) := by
  let P (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * f (m x) v a
  let Q (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * g i j (l y) v a
  have hpq (i : I) (j : Fin n) :
      Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j) = P i j - Q i j := by
    ext
    exact mul_sub ..
  simp only [hpq] at hs
  have stack := rank_tail P Q hs hd he hu hv hcost hr hw hw'
  have heq : cut β m l R f g W =
      (tagged W (fun i => tail β (P i) (Q i))).submatrix
        (fun ⟨i,y,v,t⟩ => (i,(fun j => (y j,v j)),t))
        (fun ⟨x,a,z⟩ => ((fun j => (x j,a j)),z)) := by
    ext ⟨i,y,v,t⟩ ⟨x,a,z⟩
    simp only [cut, tagged, tailTensor, Matrix.of_apply, Matrix.submatrix_apply,
      vcat, Matrix.kroneckerMap_apply, tail, Matrix.sum_apply, Finset.mul_sum,
      piKronecker_apply, ← Finset.prod_mul_distrib]
    refine congrArg (· * W i t z)
      (Finset.sum_congr rfl fun J _ => Finset.prod_congr rfl fun j _ => ?_)
    by_cases hj : j ∈ J <;> simp [hj, P, Q, mul_sub]
  rw [heq]
  exact stack.submatrix _ _

end Consecutive.Rank
end
end
end FileRankCut

-- Runs.RankSaving
section FileRankSaving
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (exp log)

variable {n : ℕ} {β lam κ B v Ns : ℝ}

def budget (n : ℕ) (β lam B Ns : ℝ) (D b : Type) : ℝ :=
  n * log (Nat.card D) + log Ns + n * log (Nat.card b) - β*lam/4*(n * B)

structure Scale (n : ℕ) (β lam κ B : ℝ) : Prop where
  hβ : 0 ≤ β
  hlam : 0 ≤ lam
  hκ : 0 ≤ κ
  hB : 0 ≤ B
  gap : 204 ≤ β*(κ-lam)
  patterns : n * log 3 + log 576 ≤ β*lam/4*(n*B)

variable {I D b V A C F T Z : Type} [Field F]

theorem Scale.afford (sc : Scale n β lam κ B) (hp : 0 ≤ 576*Ns)
    {k : ℝ} (h : k*v ≤ exp (102*(n*B)) * (576*Ns)) :
    k * exp (β*n/2 * (-κ * B)) * v ≤ exp (β*n/2 * (-lam * B)) * (576*Ns) := by
  have hn : 0 ≤ (n : ℝ) * B := mul_nonneg (by positivity) sc.hB
  have e : β*n/2 * (-κ * B) + 102*(n*B) ≤ β*n/2 * (-lam * B) := by
    linarith only [mul_le_mul_of_nonneg_right sc.gap hn]
  rw [mul_comm k, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr e) hp

theorem Scale.count (sc : Scale n β lam κ B) (D b : Type)
    [Fintype D] [Fintype b] [Nonempty D] [Nonempty b] (hp : 0 < Ns) :
    3^n * (exp (β*n/2 * (-lam * B)) * (card (D × b) : ℝ)^n * (576*Ns))
        ≤ exp (budget n β lam B Ns D b) := by
  have hD : 0 < (card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : 0 < (card b : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod, Nat.cast_mul, ← Real.log_le_iff_le_exp (by positivity)]
  unfold budget
  simp (disch := positivity) only [Nat.card_eq_fintype_card, Real.log_mul,
    Real.log_pow, Real.log_exp]
  linarith only [sc.patterns]

variable [Fintype I] [Fintype D] [Fintype b] [Fintype V] [Fintype T] [Fintype Z]

structure TagBound (W : I → Matrix T Z F) (n : ℕ) (B Ns : ℝ) : Prop where
  pos : 0 < Ns
  shared : LowRank (576*Ns) (vcat W)
  individual : ∃ v : ℝ, 0 ≤ v ∧ card I * v ≤ exp (102*(n*B)) * (576*Ns) ∧
    ∀ i, LowRank v (W i)

theorem saved_cut [Nonempty D] [Nonempty b] {m : D → A} {l : D → C}
    {R : I → Fin n → Matrix D D F} {f : A → Matrix V b F}
    {g : I → Fin n → C → Matrix V b F} {W : I → Matrix T Z F}
    (sc : Scale n β lam κ B) (hb : TagBound W n B Ns)
    (hs : HasSplit lam κ B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j))) :
    LowRank (exp (budget n β lam B Ns D b)) (cut β m l R f g W) := by
  obtain ⟨v,hv,hc,hW⟩ := hb.individual
  have hp : 0 ≤ 576*Ns := hb.shared.nonneg
  refine (rank_cut hs ?_ ?_ hp hv (sc.afford hp hc) ?_ hb.shared hW).mono
    (sc.count D b hb.pos)
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sc.hlam) sc.hB
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sc.hκ) sc.hB
  · linarith

end Consecutive.Rank
end
end
end FileRankSaving

-- Runs.RankSubset
section FileRankSubset
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.ABC.Cost

variable {I I' X Y K : Type} [Field K] [Fintype X] {n : ℕ}
  {lam κ B : ℝ} {Δ : I → Fin n → Matrix Y X K}

theorem split_pull (f : I' → I) (h : HasSplit lam κ B Δ) :
    HasSplit lam κ B (fun i j => Δ (f i) j) := by
  intro j
  obtain ⟨E,E',he,hl,hr⟩ := h j
  refine ⟨E ∘ f, E' ∘ f, fun i => he _,?_, fun i => hr _⟩
  have heq : vcat (E ∘ f) = (vcat E).submatrix (fun p => (f p.1,p.2)) id := rfl
  rw [heq]
  exact hl.submatrix _ _

end Consecutive.Rank
end
end
end FileRankSubset

-- Runs.RankScale
section FileRankScale
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.ABC
open Real (exp log)

theorem of_scale (σ : OAI.NumberTheory.ABC.Scale) :
    Scale σ.n σ.beta σ.lam σ.kappa σ.B := by
  have hs := σ.S_pos
  have hs' := σ.one_le_S
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold OAI.NumberTheory.ABC.Scale.beta; positivity
  · unfold OAI.NumberTheory.ABC.Scale.lam; positivity
  · unfold OAI.NumberTheory.ABC.Scale.kappa; positivity
  · unfold OAI.NumberTheory.ABC.Scale.B; positivity
  · have he : σ.beta * (σ.kappa - σ.lam) = σ.S - 1 / σ.S ^ 15 := by
      unfold OAI.NumberTheory.ABC.Scale.beta OAI.NumberTheory.ABC.Scale.lam
        OAI.NumberTheory.ABC.Scale.kappa
      field_simp
    have hl : 1 / σ.S ^ 15 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hs') (by positivity)
    rw [he]
    linarith only [σ.hS,hl]
  · have he : σ.beta * σ.lam / 4 * (σ.n * σ.B) =
        σ.n * (σ.S ^ 185 / 4) := by
      unfold OAI.NumberTheory.ABC.Scale.beta OAI.NumberTheory.ABC.Scale.lam
        OAI.NumberTheory.ABC.Scale.B
      field_simp
    have hl : σ.S ≤ σ.S ^ 185 := le_self_pow₀ hs' (by norm_num)
    have he' : 10 ^ 10 ≤ σ.S ^ 185 := σ.hS.trans hl
    rw [he]
    linarith only [hn, mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg σ.n),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 576),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3))
        (Nat.cast_nonneg σ.n)]

end Consecutive.Rank
end
end
end FileRankScale

-- Runs.RankTags
section FileRankTags
section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ K N V : Type} [CommSemiring K]

def tags (J : ℕ) (w : V → MvPolynomial σ K) (x : N → σ → K) :
    N → Matrix (Mon σ J × Mon σ J) (V × V) K := by
  classical
  exact fun i => Matrix.of fun p q =>
    if p.2.val ≤ p.1.val then coeff (p.1.val - p.2.val) (translate (x i) (w q.1 * w q.2))
    else 0

end Consecutive.Rank
end
end
end FileRankTags

-- Runs.RankLocal
section FileRankLocal
section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Finset
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {σ K N V : Type} [Field K]

theorem vars_translate_subset (a : σ → K) (p : MvPolynomial σ K) :
    (translate a p).vars ⊆ p.vars := by
  classical
  intro i hi
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp (vars_bind₁ (fun j => C (a j) + X j) p hi)
  have : i = j := by
    simpa using vars_add_subset (C (a j)) (X j) h
  exact this.symm ▸ hj

theorem coeff_translated_zero {S : Finset σ} {m : σ →₀ ℕ}
    {p q : MvPolynomial σ K} (a : σ → K) (hp : p.vars ⊆ S) (hq : q.vars ⊆ S)
    (hx : ¬ m.support ⊆ S) : coeff m (translate a (p*q)) = 0 := by
  classical
  by_contra h
  apply hx
  intro j hj
  apply Finset.union_subset hp hq
  exact vars_mul p q (vars_translate_subset _ _
    ((mem_vars_iff_mem_support j).mpr ⟨m,mem_support_iff.mpr h,hj⟩))

open scoped Classical

def extendBox {J : ℕ} (S : Finset σ) (u : ↥S → Fin (J+1)) : σ →₀ ℕ :=
  Finsupp.onFinset S (fun i => if h : i ∈ S then (u ⟨i,h⟩).val else 0)
    (fun i hi => by by_contra hx; exact hi (by simp [hx]))

def difference {J : ℕ} (S : Finset σ) (p : Mon σ J × Mon σ J) :
    ↥S → Fin (J+1) :=
  fun i => ⟨(p.1.val - p.2.val) i.val, by
    rw [Finsupp.tsub_apply]
    exact Nat.lt_succ_of_le ((Nat.sub_le ..).trans (p.1.apply_le _))⟩

theorem extend_difference {J : ℕ} {S : Finset σ} {p : Mon σ J × Mon σ J}
    (h : (p.1.val - p.2.val).support ⊆ S) :
    extendBox S (difference S p) = p.1.val - p.2.val := by
  ext i
  rw [extendBox,Finsupp.onFinset_apply]
  by_cases hi : i ∈ S
  · simp [hi,difference]
  · have : (p.1.val - p.2.val) i = 0 := not_ne_iff.mp
      (fun hn => hi (h (Finsupp.mem_support_iff.mpr hn)))
    rw [dite_eq_right hi,this]

theorem rank_rows {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
    {M : Matrix A B K} (Y : Matrix T B K) (d : A → K) (r : A → T)
    (h : ∀ a b, M a b = d a * Y (r a) b) : LowRank (Fintype.card T) M := by
  have he : M = Matrix.diagonal d * Y.submatrix r id := by
    ext a b
    simpa using h a b
  rw [he]
  exact ((LowRank.height Y).submatrix r id).mul_left _

theorem local_bound [Finite σ] [Fintype V] (J : ℕ) {w : V → MvPolynomial σ K}
    (x : N → σ → K) {S : Finset σ} (hw : ∀ v, (w v).vars ⊆ S) (i : N) :
    LowRank ((J+1 : ℝ) ^ S.card) (tags J w x i) := by
  let d (p : Mon σ J × Mon σ J) : K :=
    if p.2.val ≤ p.1.val ∧ (p.1.val-p.2.val).support ⊆ S then 1 else 0
  let Y : Matrix (↥S → Fin (J+1)) (V × V) K := Matrix.of fun u v =>
    coeff (extendBox S u) (translate (x i) (w v.1 * w v.2))
  have he : (J+1 : ℝ)^S.card = Fintype.card (↥S → Fin (J+1)) := by
    simp
  rw [he]
  refine rank_rows Y d (difference S) ?_
  intro p v
  simp only [d,Y,tags,Matrix.of_apply]
  by_cases h : p.2.val ≤ p.1.val
  · by_cases hx : (p.1.val - p.2.val).support ⊆ S
    · simp [h,hx,extend_difference (p := p) hx]
    · simpa [h,hx] using coeff_translated_zero (x i) (hw v.1) (hw v.2) hx
  · simp [h]

end Consecutive.Rank
end
end
end FileRankLocal
