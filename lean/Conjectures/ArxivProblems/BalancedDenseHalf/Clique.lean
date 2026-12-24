import Conjectures.ArxivProblems.BalancedDenseHalf.Rounding

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/
/-
Adapted for Lean4 4.36 and weighted bisections from PalomarShot3/GapB_FullCover.lean,
shaivsaga/formal-conjectures-proofs at
a2076ef0ec5f59b8b40386a34094f27a1ddb317b.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See the entry module.
-/

namespace BDH
open scoped Classical

variable {n : ℕ}

/-- Total mass of a finitely supported profile on `Fin n`. -/
noncomputable def mass (x : Fin n → ℝ) : ℝ := ∑ i, x i

/-- Weighted degree of a vertex. -/
noncomputable def deg (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if G.Adj i j then x j else 0

noncomputable def cross (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * deg G y i

lemma mass_add (x y : Fin n → ℝ) : mass (x + y) = mass x + mass y := by
  simp only [mass, Pi.add_apply, Finset.sum_add_distrib]

lemma mass_scale (a : ℝ) (x : Fin n → ℝ) : mass (a • x) = a * mass x := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma mass_nn {x : Fin n → ℝ} (hx : 0 ≤ x) : 0 ≤ mass x :=
  Finset.sum_nonneg fun i _ => hx i

lemma cross_eq (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    cross G x y = ∑ i, ∑ j, if G.Adj i j then x i * y j else 0 := by
  simp only [cross, deg, Finset.mul_sum, mul_ite, mul_zero]

lemma cross_symm (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    cross G x y = cross G y x := by
  rw [cross_eq, cross_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G.adj_comm j i, mul_comm]

lemma cross_add (G : SimpleGraph (Fin n)) (x y z : Fin n → ℝ) :
    cross G (x + y) z = cross G x z + cross G y z := by
  simp only [cross, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma cross_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x y : Fin n → ℝ) :
    cross G (a • x) y = a * cross G x y := by
  simp only [cross, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma cross_self (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    cross G x x = 2 * cost G x := by
  let P := Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  let f := fun p : Fin n × Fin n => s(p.1, p.2)
  have hmap : ∀ p ∈ P, f p ∈ G.edgeFinset := by
    intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := G)).mpr
      (Finset.mem_filter.mp hp).2)
  have he : cross G x x = ∑ p ∈ P, x p.1 * x p.2 := by
    unfold P
    rw [Finset.sum_filter, Fintype.sum_prod_type, cross_eq]
  rw [he, ← Finset.sum_fiberwise_of_maps_to hmap, cost, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he'
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij := (SimpleGraph.mem_edgeSet (G := G)).mp (SimpleGraph.mem_edgeFinset.mp he')
    have hf : P.filter (fun p => f p = s(i, j)) = {(i, j), (j, i)} := by
      ext ⟨a, b⟩
      simp only [P, f, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · exact And.right
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hij, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hij.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hne : (i, j) ≠ (j, i) := fun h => hij.ne (congrArg Prod.fst h)
    rw [hf, Finset.sum_pair hne, Sym2.map_mk, Sym2.mul_mk]
    dsimp
    ring

lemma cost_add (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    cost G (x + y) = cost G x + cost G y + cross G x y := by
  have ht := cross_add G x y (x + y)
  rw [cross_self, cross_symm G x, cross_add, cross_symm G y (x + y), cross_add,
    cross_self, cross_self, cross_symm G y x] at ht
  linarith only [ht]

lemma cost_scale (G : SimpleGraph (Fin n)) (a : ℝ) (x : Fin n → ℝ) :
    cost G (a • x) = a ^ 2 * cost G x := by
  have ht := cross_scale G a x (a • x)
  rw [cross_self, cross_symm, cross_scale, cross_self] at ht
  linarith only [ht]

lemma cross_bound (G : SimpleGraph (Fin n)) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ cross G x y ∧ cross G x y ≤ mass x * mass y := by
  rw [cross_eq, mass, mass, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  constructor
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (hx i) (hy j)
    · exact le_rfl
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (hx i) (hy j)

lemma cost_nn (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) : 0 ≤ cost G x := by
  have h := (cross_bound G hx hx).1
  rw [cross_self] at h
  linarith only [h]

lemma indep_cost (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hi : G.CliqueFreeOn (Function.support x) 2) : cost G x = 0 := by
  unfold cost
  refine Finset.sum_eq_zero ?_
  intro e he
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij := (SimpleGraph.mem_edgeSet (G := G)).mp (SimpleGraph.mem_edgeFinset.mp he)
    rw [Sym2.map_mk, Sym2.mul_mk]
    by_cases hi' : x i = 0
    · exact mul_eq_zero.mpr (Or.inl hi')
    by_cases hj : x j = 0
    · exact mul_eq_zero.mpr (Or.inr hj)
    have hp := (G.cliqueFreeOn_two).mp hi
    exact (hp (show i ∈ Function.support x from hi') (show j ∈ Function.support x from hj) hij.ne hij).elim

/-- Choose a maximum weighted degree vertex in the support. Its neighborhood
loses one from the forbidden clique size. The last inequality sums weighted
degrees only on the complementary side. -/
lemma split_max (G : SimpleGraph (Fin n)) {w : Fin n → ℝ} {k : ℕ} (hk : 0 < k)
    (hw : 0 ≤ w) (hfree : G.CliqueFreeOn (Function.support w) (k + 1)) :
    ∃ x y : Fin n → ℝ, 0 ≤ x ∧ 0 ≤ y ∧ w = x + y ∧ G.CliqueFreeOn (Function.support x) k ∧
      2 * cost G w ≤ mass x * mass w ∧ cross G x y + 2 * cost G y ≤ mass x * mass y := by
  let S := Finset.univ.filter fun i => w i ≠ 0
  have hS (i) : i ∈ S ↔ w i ≠ 0 := by simp [S]
  by_cases hn : S.Nonempty
  · obtain ⟨v, hv, hmax⟩ := S.exists_max_image (deg G w) hn
    let x := fun i => if G.Adj v i then w i else 0
    let y := fun i => if G.Adj v i then 0 else w i
    have hx : 0 ≤ x := by
      intro i
      change 0 ≤ if G.Adj v i then w i else 0
      split
      · exact hw i
      · exact le_rfl
    have hy : 0 ≤ y := by
      intro i
      change 0 ≤ if G.Adj v i then 0 else w i
      split
      · exact le_rfl
      · exact hw i
    have hw' : w = x + y := by
      funext i
      by_cases h : G.Adj v i <;> simp [x, y, h]
    have hb (z : Fin n → ℝ) (hz : 0 ≤ z) (hle : z ≤ w) :
        cross G z w ≤ mass x * mass z := by
      rw [cross, mass, mass, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases ht : z i = 0
      · simp [ht]
      have hpos : 0 < z i := lt_of_le_of_ne (hz i) (Ne.symm ht)
      have hwi := lt_of_lt_of_le hpos (hle i)
      rw [mul_comm (z i)]
      exact mul_le_mul_of_nonneg_right (hmax i ((hS i).mpr hwi.ne')) hpos.le
    refine ⟨x, y, hx, hy, hw', ?_, ?_, ?_⟩
    · refine SimpleGraph.CliqueFreeOn.subset G ?_ (hfree.of_succ G (a := v) ((hS v).mp hv))
      intro i hi
      change x i ≠ 0 at hi
      by_cases h : G.Adj v i
      · exact ⟨by simpa [x, h] using hi, h⟩
      · exact (hi (by simp [x, h])).elim
    · rw [← cross_self]
      exact hb w hw le_rfl
    · have ht := hb y hy (by rw [hw']; exact fun i => le_add_of_nonneg_left (hx i))
      rw [hw', cross_symm, cross_add, cross_self] at ht
      exact ht
  · have hw0 : w = 0 := funext fun i => by
      by_contra h
      exact hn ⟨i, (hS i).mpr h⟩
    subst w
    refine ⟨0, 0, le_rfl, le_rfl, by simp, ?_, ?_, ?_⟩
    · simpa using (SimpleGraph.cliqueFreeOn_empty (G := G) (n := k)).mpr hk.ne'
    · rw [← cross_self]; simp [cross, mass]
    · rw [← cross_self]; simp [cross, mass]

/-- Weighted Mantel on the support. -/
lemma mantel (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : 0 ≤ w) (hfree : G.CliqueFreeOn (Function.support w) 3) :
    cost G w ≤ mass w ^ 2 / 4 := by
  obtain ⟨x, y, _, hy, hxy, hi, _, hb⟩ := split_max G (k := 2) (by decide) hw hfree
  rw [hxy, cost_add, indep_cost G hi, mass_add]
  linarith only [hb, cost_nn G hy, sq_nonneg (mass x - mass y)]

/-- Weighted Turán for the complementary part of a maximum neighborhood. -/
lemma turan (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : 0 ≤ w) (hfree : G.CliqueFree 4) :
    cost G w ≤ mass w ^ 2 / 3 := by
  obtain ⟨x, y, hx, hy, hxy, hi, _, hb⟩ :=
    split_max G (k := 3) (by decide) hw (hfree.cliqueFreeOn G)
  rw [hxy, cost_add, mass_add]
  linarith only [mantel G hx hi, hb, cost_nn G hy, sq_nonneg (mass x - 2 * mass y)]

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ}

abbrev Profile (n : ℕ) := Fin n → ℝ

def wt (X f : Profile n) : ℝ := ∑ i, X i*f i

variable {W X Y Z f g : Profile n} {a b : ℝ}

theorem wt_add (X Y f : Profile n) : wt (X+Y) f = wt X f+wt Y f := by
  simp only [wt,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem wt_sub (X Y f : Profile n) : wt (X-Y) f = wt X f-wt Y f := by
  simp only [wt,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem wt_scale (a : ℝ) (X f : Profile n) : wt (a • X) f = a * wt X f := by
  simp only [wt,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem wt_sum (X f g : Profile n) :
    wt X (fun i => f i+g i) = wt X f+wt X g := by
  simp only [wt,mul_add,Finset.sum_add_distrib]

theorem wt_diff (X f g : Profile n) :
    wt X (fun i => f i-g i) = wt X f-wt X g := by
  simp only [wt,mul_sub,Finset.sum_sub_distrib]

theorem wt_factor (a : ℝ) (X f : Profile n) :
    wt X (fun i => a*f i) = a * wt X f := by
  simp only [wt,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem wt_const (X : Profile n) (a : ℝ) : wt X (fun _ => a) = a * mass X := by
  simp only [wt,mass,← Finset.sum_mul,mul_comm a]

theorem wt_le (hx : 0 ≤ X) (h : ∀ i, 0 < X i → f i ≤ g i) : wt X f ≤ wt X g := by
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (show 0 ≤ X i from hx i).eq_or_lt with h0|h0
  · simp [← h0]
  exact mul_le_mul_of_nonneg_left (h i h0) h0.le

theorem wt_eq (hx : 0 ≤ X) (h : ∀ i, 0 < X i → f i = g i) : wt X f = wt X g :=
  le_antisymm (wt_le hx fun i hi => (h i hi).le) (wt_le hx fun i hi => (h i hi).ge)

theorem wt_upper (hx : 0 ≤ X) (h : ∀ i, 0 < X i → f i ≤ a) : wt X f ≤ a * mass X := by
  rw [← wt_const]
  exact wt_le hx h

theorem wt_lower (hx : 0 ≤ X) (h : ∀ i, 0 < X i → a ≤ f i) : a * mass X ≤ wt X f := by
  rw [← wt_const]
  exact wt_le hx h

theorem wt_nonneg (hx : 0 ≤ X) (h : ∀ i, 0 < X i → 0 ≤ f i) : 0 ≤ wt X f := by
  simpa only [zero_mul] using wt_lower hx h

theorem mass_sub (X Y : Profile n) : mass (X-Y) = mass X-mass Y := by
  simp only [mass,Pi.sub_apply,Finset.sum_sub_distrib]

theorem mass_mono (h : X ≤ Y) : mass X ≤ mass Y :=
  Finset.sum_le_sum fun i _ => h i

theorem mass_zero {X : Profile n} (hx : 0 ≤ X) (h : mass X = 0) : X = 0 := by
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := X)
    (fun j _ => hx j)).mp h i (Finset.mem_univ _)

theorem pick {X : Profile n} (hx : 0 < mass X) :
    ∃ i, 0 < X i := by
  by_contra! hn
  exact hx.not_ge (Finset.sum_nonpos fun i _ => hn i)

theorem best (hx : 0 < mass X) (f : Profile n) :
    ∃ i, 0 < X i ∧ ∀ j, 0 < X j → f j ≤ f i := by
  obtain ⟨i,hi⟩ := pick hx
  obtain ⟨v,hv,hh⟩ := (Finset.univ.filter fun j => 0 < X j).exists_max_image f
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  exact ⟨v,(Finset.mem_filter.mp hv).2,fun j hj => hh j (by simp [hj])⟩

theorem sq_tangent (hx : 0 ≤ X) (f : Profile n) (a : ℝ) :
    2*a*wt X f-a^2*mass X ≤ wt X (fun i => f i^2) := by
  rw [← wt_factor,← wt_const,← wt_diff]
  exact wt_le hx fun i _ => by linarith [sq_nonneg (f i-a)]

theorem sq_cauchy (hx : 0 ≤ X) (f : Profile n) :
    wt X f ^ 2 ≤ mass X * wt X (fun i => f i^2) := by
  rcases (mass_nn hx).eq_or_lt with he|hp
  · rw [mass_zero hx he.symm]
    simp [wt,mass]
  have ht := sq_tangent hx f (wt X f/mass X)
  field_simp at ht
  linarith

theorem mix_nn (hx : 0 ≤ X) (hy : 0 ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a • X + b • Y := add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)

theorem down (hx : 0 ≤ X) (ha : a ≤ 1) : a • X ≤ X := by
  intro i
  exact mul_le_of_le_one_left (hx i) ha

theorem trim (hx : 0 ≤ X) (ha : 0 ≤ a) (hu : a ≤ mass X) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b*mass X = a := by
  rcases (mass_nn hx).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  exact ⟨a/mass X,div_nonneg ha h.le,(div_le_one h).mpr hu,div_mul_cancel₀ a h.ne'⟩

theorem piece (hx : 0 ≤ X) (hy : 0 ≤ Y) (h : X+Y = W) :
    X ≤ W ∧ Y ≤ W := h ▸ ⟨le_add_of_nonneg_right hy,le_add_of_nonneg_left hx⟩

end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

def nb (G : SimpleGraph (Fin n)) (X : Profile n) (v : Fin n) : Profile n :=
  fun i => if G.Adj v i then X i else 0

def rest (G : SimpleGraph (Fin n)) (X : Profile n) (v : Fin n) : Profile n :=
  X - nb G X v

def hole (G : SimpleGraph (Fin n)) (X Y : Profile n) : ℝ :=
  mass X * mass Y - cross G X Y

def vacant (G : SimpleGraph (Fin n)) (X : Profile n) (v : Fin n) : ℝ :=
  mass X - deg G X v

variable (G) in
theorem wt_deg (X Y : Profile n) : wt X (deg G Y) = cross G X Y := rfl

theorem nb_nn (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (i : Fin n) : 0 ≤ nb G X i := by
  intro j
  change 0 ≤ if G.Adj i j then X j else 0
  split
  · exact hx j
  · exact le_rfl

theorem nb_le (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (i : Fin n) : nb G X i ≤ X := by
  intro j
  unfold nb
  split
  · exact le_rfl
  · exact hx j

theorem rest_nn (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (i : Fin n) : 0 ≤ rest G X i :=
  sub_nonneg.mpr (nb_le G hx i)

theorem rest_le (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (i : Fin n) : rest G X i ≤ X :=
  sub_le_self _ (nb_nn G hx i)

theorem nb_rest (G : SimpleGraph (Fin n)) (X : Profile n) (i : Fin n) :
    nb G X i + rest G X i = X := add_sub_cancel _ _

theorem mem_nb {i j : Fin n} (h : 0 < nb G X i j) : G.Adj i j ∧ 0 < X j := by
  unfold nb at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact False.elim (lt_irrefl _ h)

theorem mem_rest {i j : Fin n} (h : 0 < rest G X i j) : ¬G.Adj i j ∧ 0 < X j := by
  simp only [rest,Pi.sub_apply,nb] at h
  split at h
  · simp at h
  · exact ⟨by assumption,by simpa using h⟩

variable (G) in
theorem mass_nb (X : Profile n) (i : Fin n) : mass (nb G X i) = deg G X i := rfl

variable (G) in
theorem mass_rest (X : Profile n) (i : Fin n) : mass (rest G X i) = vacant G X i := by
  rw [rest,mass_sub,mass_nb,vacant]

theorem deg_nn (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (i : Fin n) : 0 ≤ deg G X i :=
  mass_nn (nb_nn G hx i)

theorem deg_le (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (i : Fin n) : deg G X i ≤ mass X :=
  mass_mono (nb_le G hx i)

theorem vacant_nn (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (i : Fin n) : 0 ≤ vacant G X i :=
  sub_nonneg.mpr (deg_le G hx i)

theorem nb_mono (G : SimpleGraph (Fin n)) (h : X ≤ Y) (i : Fin n) : nb G X i ≤ nb G Y i := by
  intro j
  unfold nb
  split
  · exact h j
  · exact le_rfl

theorem deg_mono (G : SimpleGraph (Fin n)) (h : X ≤ Y) (i : Fin n) : deg G X i ≤ deg G Y i :=
  mass_mono (nb_mono G h i)

theorem deg_add (G : SimpleGraph (Fin n)) (X Y : Profile n) (i : Fin n) :
    deg G (X+Y) i = deg G X i + deg G Y i := by
  simp only [deg,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

theorem deg_scale (G : SimpleGraph (Fin n)) (a : ℝ) (X : Profile n) (i : Fin n) :
    deg G (a • X) i = a * deg G X i := by
  simp only [deg,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

theorem cross_add_right (G : SimpleGraph (Fin n)) (X Y P : Profile n) :
    cross G X (Y+P) = cross G X Y + cross G X P := by
  rw [cross_symm,cross_add,cross_symm G Y,cross_symm G P]

theorem cross_scale_right (G : SimpleGraph (Fin n)) (a : ℝ) (X Y : Profile n) :
    cross G X (a • Y) = a * cross G X Y := by
  rw [cross_symm,cross_scale,cross_symm]

theorem cross_sub (G : SimpleGraph (Fin n)) (X Y P : Profile n) :
    cross G (X-Y) P = cross G X P - cross G Y P := wt_sub X Y (deg G P)

theorem cross_sub_right (G : SimpleGraph (Fin n)) (X Y P : Profile n) :
    cross G X (Y-P) = cross G X Y - cross G X P := by
  rw [cross_symm,cross_sub,cross_symm G Y,cross_symm G P]

theorem cost_sub (G : SimpleGraph (Fin n)) (X Y : Profile n) :
    cost G (X-Y) = cost G X + cost G Y - cross G X Y := by
  have h := cross_self G (X-Y)
  rw [cross_sub,cross_sub_right,cross_sub_right,cross_self,cross_self,cross_symm G Y X] at h
  linarith

theorem cross_mono (G : SimpleGraph (Fin n)) (hx : X ≤ Y) (hp : 0 ≤ P) :
    cross G X P ≤ cross G Y P :=
  sub_nonneg.mp (by rw [← cross_sub]; exact (cross_bound G (sub_nonneg.mpr hx) hp).1)

theorem cost_mono (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (hy : X ≤ Y) :
    cost G X ≤ cost G Y := by
  have hc := cost_add G X (Y-X)
  rw [add_sub_cancel] at hc
  linarith [cost_nn G (sub_nonneg.mpr hy), (cross_bound G hx (sub_nonneg.mpr hy)).1]

theorem wt_vacant (G : SimpleGraph (Fin n)) (X Y : Profile n) :
    wt X (vacant G Y) = hole G X Y := by
  unfold vacant hole
  rw [wt_diff,wt_const,wt_deg,mul_comm]

theorem hole_nn (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ hole G X Y :=
  sub_nonneg.mpr (cross_bound G hx hy).2

theorem hole_symm (G : SimpleGraph (Fin n)) (X Y : Profile n) :
    hole G X Y = hole G Y X := by rw [hole,hole,mul_comm,cross_symm]

theorem hole_add (G : SimpleGraph (Fin n)) (X Y P : Profile n) :
    hole G (X+Y) P = hole G X P + hole G Y P := by
  rw [← wt_vacant,wt_add,wt_vacant,wt_vacant]

theorem hole_scale (G : SimpleGraph (Fin n)) (a : ℝ) (X P : Profile n) :
    hole G (a • X) P = a * hole G X P := by
  rw [← wt_vacant,wt_scale,wt_vacant]

theorem wt_nb (G : SimpleGraph (Fin n)) (X f : Profile n) (i : Fin n) :
    wt (nb G X i) f = deg G (X*f) i := by
  simp only [wt,nb,deg,Pi.mul_apply,ite_mul,zero_mul]

theorem wt_rest (G : SimpleGraph (Fin n)) (X f : Profile n) (i : Fin n) :
    wt (rest G X i) f = vacant G (X*f) i := by
  rw [rest,wt_sub,wt_nb]
  rfl

theorem wt_exchange (G : SimpleGraph (Fin n)) (X Y f : Profile n) :
    wt X (fun i => wt (nb G Y i) f) = wt Y (fun i => deg G X i*f i) := by
  simp only [wt_nb,wt_deg,cross_symm G X]
  unfold cross wt
  simp only [Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem wt_exchange_rest (G : SimpleGraph (Fin n)) (X Y f : Profile n) :
    wt X (fun i => wt (rest G Y i) f) = wt Y (fun i => vacant G X i*f i) := by
  simp only [rest,wt_sub,wt_diff,wt_const,wt_exchange,vacant,sub_mul,wt_factor]
  ring

end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

def Indep (G : SimpleGraph (Fin n)) (X : Profile n) :=
  G.CliqueFreeOn (Function.support X) 2

def Tri (G : SimpleGraph (Fin n)) (X : Profile n) :=
  G.CliqueFreeOn (Function.support X) 3

theorem support_le {X Y : Profile n} (hx : 0 ≤ X) (hy : X ≤ Y) :
    Function.support X ⊆ Function.support Y := by
  intro i hi
  exact (lt_of_lt_of_le (lt_of_le_of_ne (hx i) (Ne.symm hi)) (hy i)).ne'

theorem Indep.sub (h : Indep G X) (hy : 0 ≤ Y) (hle : Y ≤ X) : Indep G Y :=
  SimpleGraph.CliqueFreeOn.subset G (support_le hy hle) h

theorem Tri.sub (h : Tri G X) (hy : 0 ≤ Y) (hle : Y ≤ X) : Tri G Y :=
  SimpleGraph.CliqueFreeOn.subset G (support_le hy hle) h

theorem Indep.free (h : Indep G X) {i j : Fin n} (hi : 0 < X i) (hj : 0 < X j) :
    ¬G.Adj i j := fun he => (G.cliqueFreeOn_two.mp h) hi.ne' hj.ne' he.ne he

theorem independent (hx : 0 ≤ X)
    (h : ∀ i j, 0 < X i → 0 < X j → ¬G.Adj i j) : Indep G X := by
  apply G.cliqueFreeOn_two.mpr
  intro i hi j hj _
  exact h i j (lt_of_le_of_ne (hx i) (Ne.symm hi)) (lt_of_le_of_ne (hx j) (Ne.symm hj))

theorem Indep.zero (h : Indep G X) : cost G X = 0 := indep_cost G h

theorem Indep.scale (h : Indep G X) (a : ℝ) : Indep G (a • X) := by
  refine SimpleGraph.CliqueFreeOn.subset G ?_ h
  intro i hi hx
  exact hi (by simp [show X i = 0 from hx])

theorem Indep.deg_zero (h : Indep G X) {i : Fin n} (hi : 0 < X i) :
    deg G X i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  split
  · rename_i hij
    by_contra hj
    exact (G.cliqueFreeOn_two.mp h) hi.ne' hj hij.ne hij
  · exact rfl

theorem Tri.bound (h : Tri G X) (hx : 0 ≤ X) : cost G X ≤ mass X ^ 2 / 4 :=
  mantel G hx h

theorem Tri.neighbor (h : Tri G X) {i : Fin n} (hi : 0 < X i) :
    Indep G (nb G X i) := by
  refine SimpleGraph.CliqueFreeOn.subset G ?_ (SimpleGraph.CliqueFreeOn.of_succ G h
    (a := i) hi.ne')
  intro j hj
  change nb G X i j ≠ 0 at hj
  unfold nb at hj
  split at hj
  · exact ⟨hj,by assumption⟩
  · contradiction

theorem triangle (h : G.CliqueFree 4) (X : Profile n) (i : Fin n) :
    Tri G (nb G X i) := by
  have hh : G.CliqueFreeOn Set.univ (3+1) := h.cliqueFreeOn G
  refine SimpleGraph.CliqueFreeOn.subset G ?_ (hh.of_succ G (a := i) (Set.mem_univ _))
  intro j hj
  change nb G X i j ≠ 0 at hj
  unfold nb at hj
  split at hj
  · exact ⟨Set.mem_univ _,by assumption⟩
  · contradiction

theorem common (h : G.CliqueFree 4) (X : Profile n) {i j : Fin n}
    (hij : G.Adj i j) : Indep G (nb G (nb G X i) j) := by
  have ht := triangle h (fun _ => 1) i
  have hj : 0 < nb G (fun _ => 1) i j := by simp [nb,hij]
  refine SimpleGraph.CliqueFreeOn.subset G ?_ (ht.neighbor hj)
  intro k hk
  change nb G (nb G X i) j k ≠ 0 at hk
  change nb G (nb G (fun _ => 1) i) j k ≠ 0
  simp only [nb] at hk ⊢
  split_ifs at hk ⊢ <;> simp_all

theorem Tri.disjoint (h : Tri G X) (hx : 0 ≤ X) {i j : Fin n} (hi : 0 < X i)
    (hj : 0 < X j) (hij : G.Adj i j) :
    nb G X i + nb G X j ≤ X := by
  intro k
  simp only [Pi.add_apply,nb]
  split_ifs with hik hjk hjk
  · rcases (show 0 ≤ X k from hx k).eq_or_lt with h0|h0
    · simp [← h0]
    have h1 : 0 < nb G X i j := by simp [nb,hij,hj]
    have h2 : 0 < nb G X i k := by simp [nb,hik,h0]
    exact ((h.neighbor hi).free h1 h2 hjk).elim
  · simp
  · simp
  · simpa using (show 0 ≤ X k from hx k)

theorem Indep.estimate (h : Indep G P) (hp : 0 ≤ P) (hle : P ≤ X) :
    cost G X ≤ mass X * (mass X - mass P) := by
  have hr := sub_nonneg.mpr hle
  have ht := cross_bound G (add_nonneg hp hr) hr
  rw [add_sub_cancel,mass_sub] at ht
  have hu := cost_add G P (X-P)
  rw [add_sub_cancel,h.zero] at hu
  have hv := cross_add G P (X-P) (X-P)
  rw [add_sub_cancel,cross_self] at hv
  linarith only [hu,hv,ht.2,cost_nn G hr]

theorem Tri.remove (h : Tri G X) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hle : Y ≤ X) :
    cost G X ≤ cost G Y + (mass X - mass Y) * mass X := by
  have hr := sub_nonneg.mpr hle
  have ht := cross_bound G hx hr
  rw [mass_sub] at ht
  have hu := cost_sub G X (X-Y)
  rw [sub_sub_cancel] at hu
  linarith only [hu,ht.2,cost_nn G hr]

end

end BDH
