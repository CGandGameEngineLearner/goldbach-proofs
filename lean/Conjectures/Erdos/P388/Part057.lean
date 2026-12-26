import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Expand
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.JetBasic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.JetInverse
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.WeightsBasic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Binomial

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

-- Runs.DetectReps
section FileDetectReps
section
namespace Consecutive.Detect

open Finset MvPolynomial OAI.NumberTheory.ABC.Witt

variable {α ι κ σ K : Type*} [Field K] [Fintype ι]

theorem avoid [Fintype K] (s : Finset α) (v : α → ι → K)
    (hcard : #s < Fintype.card K) (h : ∀ a ∈ s, ∃ i, v a i ≠ 0) :
    ∃ c : ι → K, ∀ a ∈ s, ∑ i, c i * v a i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc⟩ := ih (lt_of_le_of_lt (card_le_card (subset_insert ..)) hcard)
      (fun b hb => h b (mem_insert_of_mem hb))
    obtain ⟨j,hj⟩ := h a (mem_insert_self ..)
    let bad (b : α) := -(∑ i, c i * v b i) / v b j
    have hlt : #((insert a s).image bad) < #(univ : Finset K) := by
      rw [card_univ]
      exact card_image_le.trans_lt hcard
    obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun i => c i + if j = i then t else 0, ?_⟩
    intro b hb
    simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    by_cases hbj : v b j = 0
    · have hba : b ≠ a := fun he => hj (he ▸ hbj)
      rw [hbj, mul_zero, add_zero]
      exact hc b ((mem_insert.mp hb).resolve_left hba)
    intro hz
    apply ht
    exact mem_image.mpr ⟨b,hb, ((eq_div_iff hbj).mpr (eq_neg_of_add_eq_zero_right hz)).symm⟩

variable {p s : ℕ} [Fact p.Prime]

noncomputable def lin (c : ι → K) (f : ι → WP σ s K) : WP σ s K :=
  ∑ i, C (c i) * f i

theorem lin_degree {c : ι → K} {f : ι → WP σ s K} {w : σ × Fin s → ℝ} {d : ℝ}
    (hf : ∀ i, Deg w d (f i)) : Deg w d (lin c f) :=
  Deg.sum fun i _ => (hf i).C_mul _

theorem lin_jet {f L : ι → WP σ s K} {z : σ → W p s K} {d J : WP σ s K}
    {ρ : ℝ} (h : ∀ i, Jet z ρ (J * f i) (d * L i)) (c : ι → K) :
    Jet z ρ (J * lin c f) (d * lin c L) := by
  rw [lin, lin, Finset.mul_sum, Finset.mul_sum]
  apply Jet.sum
  intro i _
  rw [mul_left_comm J, mul_left_comm d]
  exact (h i).mul_left _

omit [Fact p.Prime] in
theorem lin_nonvanishing [Fintype K] [Fintype α] (f : ι → WP σ s K)
    (T : α → σ → W p s K) (hcard : Fintype.card α < Fintype.card K)
    (h : ∀ a, ∃ i, waeval (T a) (f i) ≠ 0) :
    ∃ c : ι → K, ∀ a, waeval (T a) (lin c f) ≠ 0 := by
  obtain ⟨c,hc⟩ := avoid univ (fun a i => waeval (T a) (f i))
    (by simpa using hcard) (fun a _ => h a)
  refine ⟨c,fun a => ?_⟩
  simpa [lin, waeval_C] using hc a (mem_univ _)

variable [Fintype κ]

theorem vanish_jet {J d t V : WP σ s K} {f R L A H : κ → WP σ s K}
    {z : σ → W p s K} {ρ : ℝ}
    (heq : t + V = ∑ i, R i * f i)
    (hjet : ∀ i, Jet z ρ (J * f i) (d * L i))
    (hsplit : ∀ i, Jet z ρ (d * R i) (A i + t * H i)) :
    Jet z ρ (J * (d * V - ∑ i, A i * f i))
      (d * t * ((∑ i, H i * L i) - J)) := by
  have haux : Jet z ρ (J * d * (t + V))
      (J * (∑ i, A i * f i) + d * t * (∑ i, H i * L i)) := by
    rw [heq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    apply Jet.sum
    intro i _
    refine Jet.trans (g := J * (d * R i) * f i) ?_ ?_
    · exact Jet.of_eq (by ring)
    apply (((hsplit i).mul_left J).mul_right (f i)).trans
    refine Jet.trans (g := J * (A i * f i) + t * H i * (J * f i)) ?_ ?_
    · exact Jet.of_eq (by ring)
    apply ((Jet.refl (J * (A i * f i))).add ((hjet i).mul_left (t * H i))).trans
    exact Jet.of_eq (by ring)
  have h := haux.sub (Jet.refl (J * (d*t + ∑ i, A i * f i)))
  exact (Jet.of_eq (by ring)).trans (h.trans (Jet.of_eq (by ring)))

def Form (J d t V : WP σ s K) (f L : ι → WP σ s K) (idx : κ → ι)
    (A H : κ → WP σ s K) (F G : WP σ s K) : Prop :=
  (∃ c : ι → K, F = J * (t * lin c f) ∧ G = d * t * lin c L) ∨
    (F = J * (d * V - ∑ i, A i * f (idx i)) ∧
     G = d * t * ((∑ i, H i * L (idx i)) - J))

theorem representatives [Fintype α] [Fintype K]
    {J d t V : WP σ s K} {f L : ι → WP σ s K} {R A H : κ → WP σ s K}
    (idx : κ → ι) {Z : Set (σ → W p s K)} (T : α → σ → W p s K)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ a, T a ∈ Z)
    (hJ : ∀ a, waeval (T a) J ≠ 0) (hm : ∀ a, waeval (T a) (d*t) ≠ 0)
    (hcard : Fintype.card α < Fintype.card K)
    (hreach : ∀ a b i, waeval (T a) (f (idx i)) ≠ 0 → ∃ j, waeval (T b) (f j) ≠ 0)
    (heq : t + V = ∑ i, R i * f (idx i))
    (hjet : ∀ z ∈ Z, ∀ i, Jet z ρ (J * f i) (d * L i))
    (hsplit : ∀ z ∈ Z, ∀ i, Jet z ρ (d * R i) (A i + t * H i)) :
    ∃ F G : WP σ s K, (∀ z ∈ Z, Jet z ρ F G) ∧ d*t ∣ G ∧
      (∀ a, waeval (T a) F = waeval (T a) G ∧ waeval (T a) G ≠ 0) ∧
      Form J d t V f L idx A H F G := by
  by_cases hw : ∃ a i, waeval (T a) (f (idx i)) ≠ 0
  · obtain ⟨a,i,hi⟩ := hw
    obtain ⟨c,hc⟩ := lin_nonvanishing f T hcard (fun b => hreach a b i hi)
    let F := J * (t * lin c f)
    let G := d * t * lin c L
    have hj (z) (hz : z ∈ Z) : Jet z ρ F G := by
      change Jet z ρ (J * (t * lin c f)) (d * t * lin c L)
      rw [mul_left_comm J, mul_comm d t, mul_assoc]
      exact (lin_jet (hjet z hz) c).mul_left _
    refine ⟨F,G,hj,dvd_mul_right ..,?_,.inl ⟨c,rfl,rfl⟩⟩
    intro b
    have hv := (hj _ (hT b)).waeval hρ
    refine ⟨hv, ?_⟩
    have hm' := hm b
    rw [map_mul] at hm'
    rw [← hv, show F = _ from rfl, map_mul, map_mul]
    exact mul_ne_zero (hJ b) (mul_ne_zero (right_ne_zero_of_mul hm') (hc b))
  · push Not at hw
    let F := J * (d * V - ∑ i, A i * f (idx i))
    let G := d * t * ((∑ i, H i * L (idx i)) - J)
    have hj (z) (hz : z ∈ Z) : Jet z ρ F G :=
      vanish_jet (L := L ∘ idx) heq (fun i => hjet z hz (idx i)) (hsplit z hz)
    refine ⟨F,G,hj,dvd_mul_right ..,?_,.inr ⟨rfl,rfl⟩⟩
    intro b
    have hv := (hj _ (hT b)).waeval hρ
    refine ⟨hv, ?_⟩
    have hsum := congrArg (waeval (T b)) heq
    simp only [map_add, map_sum, map_mul, hw b, mul_zero, sum_const_zero] at hsum
    have hV := eq_neg_of_add_eq_zero_right hsum
    rw [← hv]
    dsimp only [F]
    simp only [map_mul, map_sub, map_sum, hw b, mul_zero, sum_const_zero, sub_zero, hV, mul_neg]
    exact neg_ne_zero.mpr (mul_ne_zero (hJ b) (by simpa only [map_mul] using hm b))

theorem Form.bounds {J d t V : WP σ s K} {f L : ι → WP σ s K} {idx : κ → ι}
    {A H : κ → WP σ s K} {F G : WP σ s K}
    (h : Form J d t V f L idx A H F G)
    {w : σ × Fin s → ℝ} {j D T v a b x y : ℝ}
    (hJ : Deg w j J) (hd : Deg w D d) (ht : Deg w T t) (hV : Deg w v V)
    (hf : ∀ i, Deg w x (f i)) (hL : ∀ i, Deg w y (L i))
    (hA : ∀ i, Deg w a (A i)) (hH : ∀ i, Deg w b (H i)) :
    Deg w (j + max (T+x) (max (D+v) (a+x))) F ∧
    Deg w (D+T + max y (max (b+y) j)) G := by
  rcases h with ⟨c,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hJ.mul ((ht.mul (lin_degree hf)).mono (le_max_left ..)),
      (hd.mul ht).mul ((lin_degree hL).mono (le_max_left ..))⟩
  · have ha := Deg.sum (s := univ) (fun i _ => (hA i).mul (hf (idx i)))
    have hb := Deg.sum (s := univ) (fun i _ => (hH i).mul (hL (idx i)))
    exact ⟨hJ.mul ((((hd.mul hV).mono (le_max_left ..)).sub
        (ha.mono (le_max_right ..))).mono (le_max_right ..)),
      (hd.mul ht).mul (((hb.mono (le_max_left ..)).sub
        (hJ.mono (le_max_right ..))).mono (le_max_right ..))⟩

end Consecutive.Detect
end
end FileDetectReps

-- Runs.DetectDecomp
section FileDetectDecomp
section
namespace Consecutive.Detect

open MvPolynomial Finset OAI.NumberTheory.ABC.Witt

variable {β σ K : Type*} [Fintype β] [Field K] {s p : ℕ}

def Decomp (p : ℕ) (w : σ → ℝ) (δ e : ℝ) (U : β → WP σ s K) (R : WP σ s K) : Prop :=
  ∃ q : β → WP σ s K, R = ∑ i, q i * U i ∧
    (∀ i, Deg (scaledWt p w) δ (q i)) ∧ (∀ i, Deg (energy p) e (q i))

namespace Decomp

variable {w : σ → ℝ} {δ e : ℝ} {U : β → WP σ s K} {R S : WP σ s K}

theorem zero : Decomp p w δ e U 0 :=
  ⟨fun _ => 0, by simp, fun _ => .zero, fun _ => .zero⟩

theorem add (h : Decomp p w δ e U R) (h' : Decomp p w δ e U S) :
    Decomp p w δ e U (R + S) := by
  obtain ⟨q,rfl,hq,he⟩ := h
  obtain ⟨v,rfl,hv,hf⟩ := h'
  exact ⟨fun i => q i + v i, by simp only [add_mul, sum_add_distrib],
    fun i => (hq i).add (hv i), fun i => (he i).add (hf i)⟩

theorem sum {ι : Type*} {t : Finset ι} {f : ι → WP σ s K}
    (h : ∀ i ∈ t, Decomp p w δ e U (f i)) : Decomp p w δ e U (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem single (i : β) (hR : Deg (scaledWt p w) δ R) (he : Deg (energy p) e R) :
    Decomp p w δ e U (R * U i) := by
  classical
  refine ⟨fun j => if i = j then R else 0, by simp [ite_mul], ?_, ?_⟩
  · intro j
    dsimp only
    split
    · exact hR
    · exact .zero
  · intro j
    dsimp only
    split
    · exact he
    · exact .zero

theorem C_mul (h : Decomp p w δ e U R) (c : K) : Decomp p w δ e U (C c * R) := by
  obtain ⟨q,rfl,hq,he⟩ := h
  exact ⟨fun i => C c * q i, by simp only [Finset.mul_sum, mul_assoc],
    fun i => (hq i).C_mul _, fun i => (he i).C_mul _⟩

theorem mono {δ' e' : ℝ} (h : Decomp p w δ e U R) (hδ : δ ≤ δ') (he : e ≤ e') :
    Decomp p w δ' e' U R := by
  obtain ⟨q,rfl,hq,hf⟩ := h
  exact ⟨q,rfl,fun i => (hq i).mono hδ, fun i => (hf i).mono he⟩

theorem split [Fact p.Prime] {d t : WP σ s K} {r q : β → WP σ s K}
    {Z : Set (σ → W p s K)} {ρ cr cq : ℝ}
    (h : Decomp p w δ e U R)
    (hjet : ∀ z ∈ Z, ∀ i, Jet z ρ (d * U i) (r i + t * q i))
    (hr : ∀ i, Deg (scaledWt p w) cr (r i))
    (hq : ∀ i, Deg (scaledWt p w) cq (q i))
    (her : ∀ i, Deg (energy p) 0 (r i))
    (heq : ∀ i, Deg (energy p) 0 (q i)) :
    ∃ A H : WP σ s K, (∀ z ∈ Z, Jet z ρ (d * R) (A + t * H)) ∧
      Deg (scaledWt p w) (δ + cr) A ∧ Deg (scaledWt p w) (δ + cq) H ∧
      Deg (energy p) e A ∧ Deg (energy p) e H := by
  obtain ⟨a,rfl,ha,he⟩ := h
  refine ⟨∑ i, a i * r i, ∑ i, a i * q i, ?_,
    Deg.sum (fun i _ => (ha i).mul (hr i)), Deg.sum (fun i _ => (ha i).mul (hq i)),
    Deg.sum (fun i _ => ((he i).mul (her i)).mono (add_zero e).le),
    Deg.sum (fun i _ => ((he i).mul (heq i)).mono (add_zero e).le)⟩
  intro z hz
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply Jet.sum
  intro i _
  rw [mul_left_comm d, mul_left_comm t, ← mul_add]
  exact (hjet z hz i).mul_left _

end Decomp

end Consecutive.Detect
end
end FileDetectDecomp

-- Runs.DetectAssembly
section FileDetectAssembly
section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ K : Type*} [Field K] {p s : ℕ}

structure WPBound (p : ℕ) (w : σ → ℝ) (c e : ℝ) (f : WP σ s K) : Prop where
  deg : Deg (scaledWt p w) c f
  en : Deg (energy p) e f

namespace WPBound

variable {w : σ → ℝ} {c d e h : ℝ} {f g : WP σ s K}

theorem mono (hf : WPBound p w c e f) (hc : c ≤ d) (he : e ≤ h) :
    WPBound p w d h f := ⟨hf.deg.mono hc, hf.en.mono he⟩

theorem mul (hf : WPBound p w c e f) (hg : WPBound p w d h g) :
    WPBound p w (c+d) (e+h) (f*g) := ⟨hf.deg.mul hg.deg, hf.en.mul hg.en⟩

theorem pow (hf : WPBound p w c e f) (n : ℕ) : WPBound p w (n*c) (n*e) (f^n) :=
  ⟨hf.deg.pow _, hf.en.pow _⟩

end WPBound

def leftCost (j D T v a x : ℝ) : ℝ := j + max (T+x) (max (D+v) (a+x))

def rightCost (j D T b y : ℝ) : ℝ := D+T + max y (max (b+y) j)

variable {α ι κ β : Type*} [Fintype α] [Fintype ι] [Fintype κ] [Fintype β]
  [Fintype K] [Fact p.Prime]

theorem from_decomposition
    {J d t V : WP σ s K} {f L : ι → WP σ s K} {R : κ → WP σ s K}
    {U r q : β → WP σ s K} (idx : κ → ι)
    {Z : Set (σ → W p s K)} (T : α → σ → W p s K)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hT : ∀ a, T a ∈ Z)
    (hJ : ∀ a, waeval (T a) J ≠ 0) (hm : ∀ a, waeval (T a) (d*t) ≠ 0)
    (hcard : Fintype.card α < Fintype.card K)
    (hreach : ∀ a b i, waeval (T a) (f (idx i)) ≠ 0 → ∃ j, waeval (T b) (f j) ≠ 0)
    (heq : t + V = ∑ i, R i * f (idx i))
    (hjet : ∀ z ∈ Z, ∀ i, Jet z ρ (J * f i) (d * L i))
    (htable : ∀ z ∈ Z, ∀ i, Jet z ρ (d * U i) (r i + t * q i))
    {w : σ → ℝ} {cJ cd ct cV cf cL cr cq δ ef eL e : ℝ}
    (hdecomp : ∀ i, Decomp p w δ e U (R i))
    (bJ : WPBound p w cJ 0 J) (bd : WPBound p w cd 0 d)
    (bt : WPBound p w ct 0 t) (bV : WPBound p w cV 0 V)
    (bf : ∀ i, WPBound p w cf ef (f i)) (bL : ∀ i, WPBound p w cL eL (L i))
    (br : ∀ i, WPBound p w cr 0 (r i)) (bq : ∀ i, WPBound p w cq 0 (q i)) :
    ∃ F G : WP σ s K, (∀ z ∈ Z, Jet z ρ F G) ∧ d*t ∣ G ∧
      (∀ a, waeval (T a) F = waeval (T a) G ∧ waeval (T a) G ≠ 0) ∧
      WPBound p w (leftCost cJ cd ct cV (δ+cr) cf) (leftCost 0 0 0 0 e ef) F ∧
      WPBound p w (rightCost cJ cd ct (δ+cq) cL) (rightCost 0 0 0 e eL) G := by
  choose A H hAH using fun i =>
    (hdecomp i).split htable (fun j => (br j).deg) (fun j => (bq j).deg)
      (fun j => (br j).en) (fun j => (bq j).en)
  obtain ⟨F,G,hZ,hdiv,hh,hform⟩ :=
    representatives idx T hρ hT hJ hm hcard hreach heq hjet (A := A) (H := H)
      (fun z hz i => (hAH i).1 z hz)
  have hc := hform.bounds bJ.deg bd.deg bt.deg bV.deg
    (fun i => (bf i).deg) (fun i => (bL i).deg)
    (fun i => (hAH i).2.1) (fun i => (hAH i).2.2.1)
  have he := hform.bounds bJ.en bd.en bt.en bV.en
    (fun i => (bf i).en) (fun i => (bL i).en)
    (fun i => (hAH i).2.2.2.1) (fun i => (hAH i).2.2.2.2)
  exact ⟨F,G,hZ,hdiv,hh,⟨hc.1,he.1⟩,⟨hc.2,he.2⟩⟩

end Consecutive.Detect
end
end FileDetectAssembly

-- Runs.DetectProject
section FileDetectProject
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ τ K : Type*} [Field K] {p m : ℕ}

def project (p m : ℕ) : MvPolynomial σ K →ₐ[K] WP σ (m+1) K :=
  aeval fun i => X (i, (0 : Fin (m+1))) ^ (p^m)

def point (z : σ → W p (m+1) K) (i : σ) : K := (z i).slot 0 ^ (p^m)

@[simp] theorem project_X (p m : ℕ) (i : σ) :
    project (K := K) p m (X i) = X (i, (0 : Fin (m+1))) ^ (p^m) :=
  aeval_X _ _

@[simp] theorem project_C (p m : ℕ) (a : K) :
    project (σ := σ) p m (C a) = C a := by simp [project, algebraMap_eq]

theorem project_degree {w : σ → ℝ} {c : ℝ} {f : MvPolynomial σ K}
    (hf : Deg w c f) : WPBound p w (c*(p:ℝ)^m) 0 (project p m f) := by
  constructor
  · rw [mul_comm]
    refine (hf.scaled (pow_nonneg (Nat.cast_nonneg p) m)).aeval ?_
    intro i
    rw [Pi.smul_apply, smul_eq_mul, ← Nat.cast_pow]
    exact (Deg.X (w := scaledWt p w) (by simp [scaledWt, wt])).pow _
  · have hz : Deg 0 0 f := fun a _ => (weight_zero a).le
    refine hz.aeval ?_
    intro i
    simpa [energy] using (Deg.X (w := energy p) (i := (i,(0 : Fin (m+1))))
      (R := K) le_rfl).pow (p^m)

@[simp] theorem project_eval (z : σ → W p (m+1) K) (f : MvPolynomial σ K) :
    waeval z (project p m f) = eval (point z) f := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf => rw [map_mul, map_mul, hf, project_X, map_pow, waeval_X, map_mul, eval_X]; rfl

variable [Fact p.Prime] [CharP K p]

theorem jet_project (z : σ → W p (m+1) K) {ρ : ℝ} (hρ : ρ < (p:ℝ)^m)
    (f : MvPolynomial σ K) : Jet z ρ (project p m f) (C (eval (point z) f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add]; exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul]
    apply hf.mul
    have hh : waeval z (X (i, (0 : Fin (m+1))) - C ((z i).slot 0) : WP σ (m+1) K) = 0 := by
      simp
    have h := jet_pow_zero hh (n:=p^m) (d:=ρ) (by simpa using hρ)
    rw [sub_pow_char_pow, Jet.sub_zero_iff] at h
    rw [project_X, eval_X, point, map_pow]
    exact h

theorem jet_project_eq (z : σ → W p (m+1) K) {ρ : ℝ} (hρ : ρ < (p:ℝ)^m)
    {f g : MvPolynomial σ K} (h : eval (point z) f = eval (point z) g) :
    Jet z ρ (project p m f) (project p m g) := by
  have hf := jet_project z hρ f
  rw [h] at hf
  exact hf.trans (jet_project z hρ g).symm

theorem jet_table (z : σ → W p (m+1) K) {ρ : ℝ} (hρ : ρ < (p:ℝ)^m)
    {d U r t q : MvPolynomial σ K}
    (h : eval (point z) d * eval (point z) U =
      eval (point z) r + eval (point z) t * eval (point z) q) :
    Jet z ρ (project p m d * project p m U)
      (project p m r + project p m t * project p m q) := by
  rw [← map_mul, ← map_mul, ← map_add]
  exact jet_project_eq z hρ (by simpa using h)

end Consecutive.Detect
end
end
end FileDetectProject

-- Runs.DetectPull
section FileDetectPull
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ τ : Type*} {s p m : ℕ}

def liftPoly (K : Type*) [CommRing K] (q : MvPolynomial σ ℤ) : MvPolynomial σ K :=
  MvPolynomial.map (Int.castRingHom K) q

def digits {n : ℕ} (θ : σ) (y : Fin n → σ) : MvPolynomial σ ℤ :=
  ∑ i, X (y i) * X θ ^ i.val

variable {K : Type*} [Field K]

def pull (p : ℕ) [Fact p.Prime] (Q : τ → MvPolynomial σ ℤ) :
    WP τ s K →ₐ[K] WP σ s K :=
  waeval (fun j => expandW (liftPoly (W p s K) (Q j)))

def readAt [Fact p.Prime] (Q : τ → MvPolynomial σ ℤ) (z : σ → W p s K)
    (j : τ) : W p s K := eval z (liftPoly (W p s K) (Q j))

variable [Fact p.Prime] {Q : τ → MvPolynomial σ ℤ}

theorem pull_degree {f : WP τ s K} {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}
    (hf : Deg (scaledWt p v) d f) (hQ : ∀ i, Deg w (v i) (Q i)) :
    Deg (scaledWt p w) d (pull p Q f) :=
  hf.waeval_scaled fun i => ((hQ i).map (Int.castRingHom (W p s K))).expandW_scaled

theorem pull_energy [CharP K p] {f : WP τ s K} {e : ℝ} (Q : τ → MvPolynomial σ ℤ)
    (hf : Deg (energy p) e f) : Deg (energy p) e (pull p Q f) :=
  hf.waeval_energy fun _ => WEnergy.expandW _

theorem pull_eval (Q : τ → MvPolynomial σ ℤ) (z : σ → W p s K) (f : WP τ s K) :
    waeval z (pull p Q f) = waeval (readAt Q z) f := by
  rw [pull, algHom_waeval]
  exact waeval_congr (fun _ => map_waeval_expandW_self ..) f

theorem pull_jet {z : σ → W p s K} {ρ : ℝ} {f g : WP τ s K}
    (h : Jet (readAt Q z) ρ f g) : Jet z ρ (pull p Q f) (pull p Q g) :=
  Jet.expandW (F := fun i => liftPoly (W p s K) (Q i)) h

variable [CharP K p]

@[simp] theorem project_lift (q : MvPolynomial σ ℤ) :
    (W.base (expandW (liftPoly (W p (m+1) K) q))) ^ (p^m) =
      project p m (liftPoly K q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [liftPoly, map_C, Int.coe_castRingHom, map_intCast]
    have hp := map_intCast (iterateFrobenius (WP σ (m+1) K) p m) a
    rw [iterateFrobenius_def] at hp
    simpa using hp
  | add q r hq hr =>
    simp only [liftPoly, map_add, add_pow_char_pow] at *
    rw [hq, hr]
  | mul_X q i hq =>
    simp only [liftPoly, map_mul, map_X, expandW_X, base_wx, mul_pow, project_X] at *
    rw [hq]

theorem pull_project (Q : τ → MvPolynomial σ ℤ) (f : MvPolynomial τ K) :
    pull p Q (project p m f) = project p m (aeval (fun i => liftPoly K (Q i)) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pull, algebraMap_eq]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul, map_mul, aeval_X, project_X, map_pow]
    unfold pull
    rw [waeval_X, ← W.base_apply, project_lift]

theorem pull_base (Q : τ → MvPolynomial σ ℤ) (i : τ) :
    pull p Q (X (i, (0 : Fin (m+1))) ^ (p^m) : WP τ (m+1) K) =
      project p m (liftPoly K (Q i)) := by
  rw [← project_X, pull_project, aeval_X]

theorem pull_base_power (Q : τ → MvPolynomial σ ℤ) (i : τ) (b : ℕ) :
    pull p Q (X (i, (0 : Fin (m+1))) ^ (b*p^m) : WP τ (m+1) K) =
      project p m (liftPoly K (Q i) ^ b) := by
  rw [mul_comm b, pow_mul, map_pow, pull_base, map_pow]

end Consecutive.Detect
end
end
end FileDetectPull

-- Runs.DetectOutput
section FileDetectOutput
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {α ι κ β σ K : Type*} [Field K] {p m : ℕ}

structure Pair [Fact p.Prime] (w : σ → ℝ) (Z : Set (σ → W p (m+1) K))
    (T : α → σ → W p (m+1) K) (m₀ : MvPolynomial σ K) (ca cb ea eb : ℝ)
    (F G : WP σ (m+1) K) : Prop where
  jet : ∀ z ∈ Z, Jet z ((p:ℝ)^m/2) F G
  dvd : project p m m₀ ∣ G
  hit : ∀ a, waeval (T a) F = waeval (T a) G ∧ waeval (T a) G ≠ 0
  left : WPBound p w (ca*(p:ℝ)^m) (ea*(p:ℝ)^m) F
  right : WPBound p w (cb*(p:ℝ)^m) (eb*(p:ℝ)^m) G

theorem Pair.mono [Fact p.Prime] {w : σ → ℝ} {Z : Set (σ → W p (m+1) K)}
    {T : α → σ → W p (m+1) K} {m₀ : MvPolynomial σ K}
    {ca cb ea eb ca' cb' ea' eb' : ℝ} {F G : WP σ (m+1) K}
    (h : Pair w Z T m₀ ca cb ea eb F G) (ha : ca ≤ ca') (hb : cb ≤ cb')
    (ha' : ea ≤ ea') (hb' : eb ≤ eb') :
    Pair w Z T m₀ ca' cb' ea' eb' F G := by
  have hn := pow_nonneg (Nat.cast_nonneg (α:=ℝ) p) m
  exact ⟨h.jet,h.dvd,h.hit,h.left.mono (mul_le_mul_of_nonneg_right ha hn)
    (mul_le_mul_of_nonneg_right ha' hn), h.right.mono (mul_le_mul_of_nonneg_right hb hn)
    (mul_le_mul_of_nonneg_right hb' hn)⟩

theorem leftCost_mul (j d t v a x P : ℝ) (h : 0 ≤ P) :
    leftCost j d t v a x * P =
      leftCost (j*P) (d*P) (t*P) (v*P) (a*P) (x*P) := by
  simp only [leftCost, add_mul, max_mul_of_nonneg _ _ h]

theorem rightCost_mul (j d t b y P : ℝ) (h : 0 ≤ P) :
    rightCost j d t b y * P =
      rightCost (j*P) (d*P) (t*P) (b*P) (y*P) := by
  simp only [rightCost, add_mul, max_mul_of_nonneg _ _ h]

variable [Fintype α] [Fintype ι] [Fintype κ] [Fintype β] [Fintype K]
  [Fact p.Prime] [CharP K p]

theorem projected_pair
    {J d t V : MvPolynomial σ K} {f L : ι → WP σ (m+1) K} {R : κ → WP σ (m+1) K}
    {U r q : β → MvPolynomial σ K} (idx : κ → ι)
    {Z : Set (σ → W p (m+1) K)} (T : α → σ → W p (m+1) K)
    (hT : ∀ a, T a ∈ Z)
    (hJ : ∀ a, eval (point (T a)) J ≠ 0) (hm : ∀ a, eval (point (T a)) (d*t) ≠ 0)
    (hcard : Fintype.card α < Fintype.card K)
    (hreach : ∀ a b i, waeval (T a) (f (idx i)) ≠ 0 → ∃ j, waeval (T b) (f j) ≠ 0)
    (heq : project p m (t+V) = ∑ i, R i * f (idx i))
    (hjet : ∀ z ∈ Z, ∀ i, Jet z ((p:ℝ)^m/2) (project p m J * f i) (project p m d * L i))
    (htable : ∀ z ∈ Z, ∀ i, eval (point z) d * eval (point z) (U i) =
      eval (point z) (r i) + eval (point z) t * eval (point z) (q i))
    {w : σ → ℝ} {cJ cd ct cV cf cL cr cq δ ef eL e : ℝ}
    (hdecomp : ∀ i, Decomp p w (δ*(p:ℝ)^m) (e*(p:ℝ)^m) (fun j => project p m (U j)) (R i))
    (bJ : Deg w cJ J) (bd : Deg w cd d) (bt : Deg w ct t) (bV : Deg w cV V)
    (bf : ∀ i, WPBound p w (cf*(p:ℝ)^m) (ef*(p:ℝ)^m) (f i))
    (bL : ∀ i, WPBound p w (cL*(p:ℝ)^m) (eL*(p:ℝ)^m) (L i))
    (br : ∀ i, Deg w cr (r i)) (bq : ∀ i, Deg w cq (q i)) :
    ∃ F G, Pair w Z T (d*t)
      (leftCost cJ cd ct cV (δ+cr) cf) (rightCost cJ cd ct (δ+cq) cL)
      (leftCost 0 0 0 0 e ef) (rightCost 0 0 0 e eL) F G := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : 0 < (p:ℝ)^m := by positivity
  have hρ := half_lt_self hP
  rw [map_add] at heq
  obtain ⟨F,G,hz,hdiv,hh,ba,bb⟩ := from_decomposition idx T (half_pos hP).le hT
    (fun a => by rw [project_eval]; exact hJ a)
    (fun a => by rw [← map_mul, project_eval]; exact hm a)
    hcard hreach heq hjet (r := fun j => project p m (r j)) (q := fun j => project p m (q j))
    (fun z hz i => jet_table z hρ (htable z hz i)) hdecomp
    (project_degree bJ) (project_degree bd) (project_degree bt) (project_degree bV)
    bf bL (fun j => project_degree (br j)) (fun j => project_degree (bq j))
  refine ⟨F,G,hz,?_,hh,?_,?_⟩
  · rw [map_mul]; exact hdiv
  · rw [leftCost_mul _ _ _ _ _ _ _ hP.le, leftCost_mul _ _ _ _ _ _ _ hP.le,
      zero_mul, add_mul]
    exact ba
  · rw [rightCost_mul _ _ _ _ _ _ hP.le, rightCost_mul _ _ _ _ _ _ hP.le,
      zero_mul, add_mul]
    exact bb

end Consecutive.Detect
end
end
end FileDetectOutput

-- Runs.DetectDrop
section FileDetectDrop
section
namespace Consecutive.Detect

open Polynomial Finset

variable {F ι : Type*} [Field F]

noncomputable def moment (s : Finset ι) (v : ι → F) (u : ι → F[X]) (a : ℕ) : F[X] :=
  ∑ i ∈ s, u i * (X + C (v i)) ^ a

theorem erase_moment [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∉ s)
    (v : ι → F) (u : ι → F[X]) (a : ℕ) :
    moment s v (fun i => u i * ((X + C (v j)) - (X + C (v i)))) a =
      (X + C (v j)) * moment (insert j s) v u a - moment (insert j s) v u (a+1) := by
  simp only [moment, sum_insert hj, mul_add, mul_sum]
  have hz : (X + C (v j)) * (u j * (X + C (v j)) ^ a) =
      u j * (X + C (v j)) ^ (a + 1) := by rw [pow_succ]; ring
  rw [hz, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [pow_succ]; ring

theorem moment_descent (s : Finset ι) (v : ι → F) (u : ι → F[X]) (a d : ℕ)
    (h : ∀ c : ℕ, 0 < c → c ≤ #s → (moment s v u (a + c)).natDegree ≤ d + c) :
    (moment s v u a).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on generalizing u d with
  | empty => simp [moment]
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at h
    have hs : (moment s v (fun i => u i * ((X + C (v j)) - (X + C (v i)))) a).natDegree ≤ d+1 := by
      apply ih
      intro c hc hc'
      rw [erase_moment hj, add_assoc]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le_of_le (natDegree_X_add_C _).le (h c hc (by omega))).trans
          (by omega)
      · exact (h (c+1) (by omega) (by omega)).trans (by omega)
    rw [erase_moment hj] at hs
    have hmul := natDegree_add_le_of_degree_le hs (h 1 (by omega) (by omega))
    rw [sub_add_cancel] at hmul
    by_cases hz : moment (insert j s) v u a = 0
    · simp [hz]
    rw [natDegree_mul (monic_X_add_C _).ne_zero hz, natDegree_X_add_C] at hmul
    omega

theorem moment_lower (s : Finset ι) (v : ι → F) (u : ι → F[X]) {m d : ℕ}
    (htop : (moment s v u m).natDegree ≤ d + #s)
    (hband : ∀ b < m, m < b + #s → (moment s v u b).natDegree ≤ d) :
    ∀ b < m, (moment s v u b).natDegree ≤ d := by
  intro b hb
  generalize he : m - b = e
  induction e using Nat.strong_induction_on generalizing b with
  | ind e ih =>
    by_cases h : m < b + #s
    · exact hband b hb h
    apply moment_descent
    intro c hc hc'
    by_cases hbc : b + c = m
    · rw [hbc]
      exact htop.trans (by omega)
    exact (ih (m - (b + c)) (by omega) (b + c) (by omega) rfl).trans (by omega)

end Consecutive.Detect
end
end FileDetectDrop

-- Runs.DetectLaurent
section FileDetectLaurent
section
namespace Consecutive.Detect

open Finset Polynomial

variable {ι F : Type*} [Field F] [DecidableEq ι]

noncomputable def weight (s : Finset ι) (v : ι → F) (i : ι) : F :=
  (∏ j ∈ s.erase i, (v i - v j))⁻¹

variable {s : Finset ι} {v : ι → F}

theorem weight_moment (hv : Set.InjOn v s) {a : ℕ} (ha : a < #s) :
    (∑ i ∈ s, weight s v i * (v i) ^ a) = if #s - 1 = a then 1 else 0 := by
  have hdeg : (X ^ a : F[X]).degree < ↑(#s) := by rw [degree_X_pow]; exact_mod_cast ha
  rw [← coeff_X_pow a (#s - 1) (R := F), Lagrange.coeff_eq_sum hv hdeg]
  exact sum_congr rfl fun i _ => by simp [weight, div_eq_mul_inv, mul_comm]

theorem weight_shifted_moment (hv : Set.InjOn v s) {a : ℕ} (ha : a < #s) :
    (∑ i ∈ s, C (weight s v i) * (X + C (v i)) ^ a) = if #s - 1 = a then 1 else 0 := by
  simp_rw [add_pow, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      ← map_pow, ← map_mul, ← map_sum, weight_moment hv ha]
    split <;> simp
  · intro k hk hk0
    have hk' := mem_range.mp hk
    have he : #s - 1 ≠ a - k := by omega
    simp_rw [← mul_assoc, mul_comm (C (weight s v _)) (X^k), mul_assoc (X^k) (C _) (C _ ^ _),
      ← map_pow, ← map_mul]
    rw [← sum_mul, ← mul_sum, ← map_sum, weight_moment hv (by omega), ite_eq_right he]
    simp

noncomputable def regular (t : F[X]) (r m : ℕ) (v : F) : F[X] :=
  (t * (X + C v) ^ (r - 1)) /ₘ (X + C v) ^ m

theorem regular_bound (t : F[X]) (r m : ℕ) (v : F) :
    (regular t r m v).natDegree ≤ t.natDegree + (r - 1) - m := by
  rw [regular, natDegree_divByMonic _ ((monic_X_add_C v).pow _),
    natDegree_pow, natDegree_X_add_C, mul_one]
  apply Nat.sub_le_sub_right
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_X_add_C, mul_one]

theorem regular_error (t : F[X]) (v : F) {r m b : ℕ} (hb : b ≤ m) (hr : m < b + r) :
    (regular t r m v * (X + C v) ^ b - t * (X + C v) ^ (r - 1 - (m - b))).natDegree ≤ m := by
  let z := X + C v
  let err := regular t r m v * z ^ b - t * z ^ (r - 1 - (m - b))
  change err.natDegree ≤ m
  have hz : z ≠ 0 := X_add_C_ne_zero v
  have hd : (z ^ m).natDegree = m := by rw [natDegree_pow, natDegree_X_add_C, mul_one]
  have hre : err * z ^ (m-b) = -((t * z ^ (r-1)) %ₘ z ^ m) := by
    dsimp only [err]
    rw [sub_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
      Nat.add_sub_of_le hb, Nat.sub_add_cancel (by omega : m-b ≤ r-1)]
    rw [mul_comm (regular t r m v)]
    have h := modByMonic_add_div (t * z ^ (r-1)) (z ^ m)
    change z ^ m * ((t * z ^ (r-1)) /ₘ z^m) - _ = _
    nth_rw 2 [← h]
    ring
  by_cases he : err = 0
  · simp [he]
  apply le_trans (natDegree_le_of_dvd (dvd_mul_right _ (z ^ (m-b))) (mul_ne_zero he (pow_ne_zero _ hz)))
  rw [hre, natDegree_neg]
  exact (natDegree_modByMonic_le _ ((monic_X_add_C v).pow m)).trans_eq hd

noncomputable def multiplier (s : Finset ι) (v : ι → F) (t : F[X]) (m : ℕ) (i : ι) : F[X] :=
  C (weight s v i) * regular t #s m (v i)

theorem multiplier_bound (s : Finset ι) (v : ι → F) (t : F[X]) (m : ℕ) (i : ι) :
    (multiplier s v t m i).natDegree ≤ t.natDegree + (#s - 1) - m :=
  (natDegree_C_mul_le _ _).trans (regular_bound _ _ _ _)

theorem multiplier_moment (hv : Set.InjOn v s) (t : F[X]) {m b : ℕ} (hb : b ≤ m)
    (hband : m < b + #s) :
    (moment s v (multiplier s v t m) b - if b = m then t else 0).natDegree ≤ m := by
  let a := #s - 1 - (m-b)
  have ha : a < #s := by dsimp [a]; omega
  have hiff : #s-1 = a ↔ b = m := by dsimp [a]; omega
  have hsum : (∑ i ∈ s, C (weight s v i) * (t * (X + C (v i)) ^ a)) =
      if b = m then t else 0 := by
    simp_rw [mul_left_comm (C _) t]
    rw [← mul_sum, weight_shifted_moment hv ha]
    simp only [hiff]
    split <;> simp
  rw [← hsum, moment, ← sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [multiplier, mul_assoc, ← mul_sub]
  exact (natDegree_C_mul_le _ _).trans (regular_error t (v i) hb hband)

omit [DecidableEq ι] in

theorem shift_expand (s : Finset ι) (v : ι → F) (u : ι → F[X]) (Q : F[X]) {m : ℕ}
    (hm : Q.natDegree = m) :
    ∑ i ∈ s, u i * taylor (v i) Q =
      ∑ b ∈ range (m+1), C (Q.coeff b) * moment s v u b := by
  have he : Q = ∑ b ∈ range (m+1), C (Q.coeff b) * X ^ b := by
    rw [← hm, ← Q.as_sum_range_C_mul_X_pow]
  nth_rw 1 [he]
  simp_rw [map_sum, taylor_mul, taylor_C, taylor_X_pow, mul_sum, moment, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem extract (hv : Set.InjOn v s) (hs : 0 < #s) {n m : ℕ} (hmn : m + #s ≤ n)
    {t : F[X]} (ht : t.natDegree ≤ n) {Q : F[X]} (hQ : Q.natDegree = m) :
    ((∑ i ∈ s, multiplier s v t m i * taylor (v i) Q) -
      C Q.leadingCoeff * t).natDegree ≤ n - #s := by
  let u := multiplier s v t m
  have hmt : (moment s v u m - t).natDegree ≤ m := by
    simpa [u] using multiplier_moment hv t (le_refl m) (by omega)
  have ht0 : (moment s v u m).natDegree ≤ n - #s + #s := by
    have hn := natDegree_add_le_of_degree_le (hmt.trans (by omega : m ≤ n)) ht
    rwa [sub_add_cancel, ← Nat.sub_add_cancel (by omega : #s ≤ n)] at hn
  have hlow : ∀ b < m, (moment s v u b).natDegree ≤ n - #s := by
    apply moment_lower s v u ht0
    intro b hb h
    have hh := multiplier_moment hv t hb.le h
    simp only [ite_eq_right hb.ne, sub_zero] at hh
    exact hh.trans (by omega)
  rw [shift_expand s v u Q hQ, sum_range_succ, ← hQ, ← leadingCoeff, add_sub_assoc, ← mul_sub, hQ]
  refine natDegree_add_le_of_degree_le ?_ ((natDegree_C_mul_le _ _).trans (hmt.trans (by omega : m ≤ n - #s)))
  exact natDegree_sum_le_of_forall_le _ _ fun b hb =>
    (natDegree_C_mul_le _ _).trans (hlow b (mem_range.mp hb))

theorem laurent {n m r : ℕ} (hr : 0 < r) (hmn : m + r ≤ n)
    {t : F[X]} (ht : t.natDegree ≤ n)
    (hinj : Function.Injective (fun i : Fin r => (i.val : F))) :
    ∃ u : Fin r → F[X], (∀ i, (u i).natDegree ≤ n + r) ∧
      ∀ Q : F[X], Q.Monic → Q.natDegree = m →
        ((∑ i, u i * taylor (i.val : F) Q) - t).natDegree ≤ n - r := by
  let v := fun i : Fin r => (i.val : F)
  refine ⟨multiplier univ v t m, ?_, ?_⟩
  · intro i
    apply (multiplier_bound ..).trans
    rw [card_univ, Fintype.card_fin]
    omega
  · intro Q hm hq
    have hs : 0 < #(univ : Finset (Fin r)) := by simpa using hr
    simpa [v, hm.leadingCoeff] using
      extract (s := univ) hinj.injOn hs (by simpa using hmn) ht hq

end Consecutive.Detect
end
end FileDetectLaurent

-- Runs.DetectDirection
section FileDetectDirection
section
namespace Consecutive.Detect

open MvPolynomial Finset OAI.NumberTheory.ABC.Witt
open scoped Polynomial

variable {ι σ κ F : Type*} [Field F]

theorem deg_aeval {L : MvPolynomial σ F} {z : σ → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hL : Deg z w L) {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    Deg z (n*w) (Polynomial.aeval L f) := by
  nth_rw 1 [f.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  apply Deg.sum
  intro i hi
  apply Deg.C_mul
  exact (hL.pow i).mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hn)) hw)

theorem degreeOf_aeval_le (i : σ) (L : MvPolynomial σ F) {f : F[X]} {n : ℕ}
    (hn : f.natDegree ≤ n) :
    degreeOf i (Polynomial.aeval L f) ≤ n * degreeOf i L := by
  nth_rw 1 [f.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro j hj
  apply (degreeOf_mul_le ..).trans
  rw [degreeOf_C, zero_add]
  exact (degreeOf_pow_le ..).trans
    (Nat.mul_le_mul_right _ ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hn))

theorem deg_product_loss {w : σ → ℝ} {d : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Finset ι) (T V : ι → MvPolynomial σ F)
    (hT : ∀ i, Deg w (d i) (T i)) (hV : ∀ i, Deg w (d i - δ) (V i)) :
    Deg w ((∑ i ∈ s, d i) - δ) ((∏ i ∈ s, (T i + V i)) - ∏ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, sub_self]; exact Deg.zero
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have hall : Deg w (∑ i ∈ s, d i) (∏ i ∈ s, T i) := Deg.prod (fun i _ => hT i)
    have htv := (hT j).add ((hV j).mono (sub_le_self _ hδ))
    rw [show (T j + V j) * (∏ i ∈ s, (T i + V i)) - T j * (∏ i ∈ s, T i) =
      (T j + V j) * ((∏ i ∈ s, (T i + V i)) - ∏ i ∈ s, T i) +
      V j * (∏ i ∈ s, T i) by ring]
    exact ((htv.mul ih).mono (by linarith)).add (((hV j).mul hall).mono (by linarith))

theorem direction_loss [Fintype ι] {r n : ι → ℕ} (t v : ι → F[X])
    (ht : ∀ i, (t i).natDegree ≤ n i) (hv : ∀ i, (v i).natDegree ≤ n i - r i)
    (hn : ∀ i, r i ≤ n i) {w : σ → ℝ} {a : ι → ℝ}
    (L : ι → MvPolynomial σ F) (ha : ∀ i, 0 ≤ a i) (hL : ∀ i, Deg w (a i) (L i))
    {δ : ℝ} (hδ : 0 ≤ δ) (hdrop : ∀ i, δ ≤ r i * a i) :
    Deg w (∑ i, n i * a i) (∏ i, Polynomial.aeval (L i) (t i)) ∧
      Deg w ((∑ i, n i * a i) - δ)
        ((∏ i, Polynomial.aeval (L i) (t i + v i)) - ∏ i, Polynomial.aeval (L i) (t i)) := by
  have hT (i : ι) := deg_aeval (ha i) (hL i) (ht i)
  refine ⟨Deg.prod (fun i _ => hT i), ?_⟩
  simp only [map_add]
  apply deg_product_loss hδ _ _ _ hT
  intro i
  apply (deg_aeval (ha i) (hL i) (hv i)).mono
  rw [Nat.cast_sub (hn i), sub_mul]
  exact sub_le_sub_left (hdrop i) _

theorem one_direction {n r : ℕ} {t P : F[X]} (hr : 0 < r)
    (hinj : Function.Injective (fun i : Fin r => (i.val : F)))
    (hn : P.natDegree + r ≤ n) (ht : t.natDegree ≤ n) (hP : P.Monic)
    (L : MvPolynomial σ F) :
    ∃ V : F[X], ∃ u : Fin r → F[X], V.natDegree ≤ n-r ∧
      (∀ i, (u i).natDegree ≤ n+r) ∧
      Polynomial.aeval L (t + V) = ∑ i, Polynomial.aeval L (u i) *
        Polynomial.aeval (L + C (i.val : F)) P := by
  obtain ⟨u,hu,h⟩ := laurent hr hn ht hinj
  refine ⟨(∑ i, u i * Polynomial.taylor (i.val : F) P) - t, u, h P hP rfl, hu, ?_⟩
  rw [add_sub_cancel, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul, Polynomial.taylor_apply, Polynomial.aeval_comp, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq]

section Assembly

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

noncomputable def combine (r : ι → ℕ) (L : ι → MvPolynomial σ F)
    (u : ∀ i, Fin (r i) → F[X])
    (Q : (∀ i, Fin (r i)) → κ → MvPolynomial σ F) (j : κ) : MvPolynomial σ F :=
  ∑ h : ∀ i, Fin (r i), (∏ i, Polynomial.aeval (L i) (u i (h i))) * Q h j

omit [Fintype κ] in
theorem combine_deg {r n : ι → ℕ} {L : ι → MvPolynomial σ F}
    {u : ∀ i, Fin (r i) → F[X]} {Q : (∀ i, Fin (r i)) → κ → MvPolynomial σ F}
    (hu : ∀ i j, (u i j).natDegree ≤ n i + r i) (j : κ) {z : σ} {D : ℕ}
    (hQ : ∀ h, degreeOf z (Q h j) ≤ D) :
    degreeOf z (combine r L u Q j) ≤
      (∑ i, (n i + r i) * degreeOf z (L i)) + D := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro h _
  apply (degreeOf_mul_le ..).trans
  apply Nat.add_le_add _ (hQ h)
  apply (degreeOf_prod_le ..).trans
  exact sum_le_sum fun i _ => degreeOf_aeval_le _ _ (hu i (h i))

theorem combine_sum {r : ι → ℕ} (L : ι → MvPolynomial σ F)
    (P t V : ι → F[X]) (u : ∀ i, Fin (r i) → F[X])
    (Q : (∀ i, Fin (r i)) → κ → MvPolynomial σ F) (φ : κ → MvPolynomial σ F)
    (hp : ∀ h : ∀ i, Fin (r i), (∏ i, Polynomial.aeval (L i + C ((h i).val : F)) (P i)) =
      ∑ j, Q h j * φ j)
    (hv : ∀ i, Polynomial.aeval (L i) (t i + V i) =
      ∑ j, Polynomial.aeval (L i) (u i j) * Polynomial.aeval (L i + C (j.val : F)) (P i)) :
    (∏ i, Polynomial.aeval (L i) (t i + V i)) = ∑ j, combine r L u Q j * φ j := by
  simp_rw [hv]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib, hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [combine, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

theorem directions {r n : ι → ℕ} (L : ι → MvPolynomial σ F)
    (P t : ι → F[X]) (Q : (∀ i, Fin (r i)) → κ → MvPolynomial σ F)
    (φ : κ → MvPolynomial σ F)
    (hp : ∀ h : ∀ i, Fin (r i), (∏ i, Polynomial.aeval (L i + C ((h i).val : F)) (P i)) =
      ∑ j, Q h j * φ j)
    (hmonic : ∀ i, (P i).Monic) (ht : ∀ i, (t i).natDegree ≤ n i)
    (hn : ∀ i, (P i).natDegree + r i ≤ n i) (hr : ∀ i, 0 < r i)
    (hinj : ∀ i, Function.Injective (fun j : Fin (r i) => (j.val : F))) :
    ∃ E : MvPolynomial σ F, ∃ R : κ → MvPolynomial σ F,
      ((∏ i, Polynomial.aeval (L i) (t i)) + E = ∑ j, R j * φ j) ∧
      (∀ j z D, (∀ h, degreeOf z (Q h j) ≤ D) →
        degreeOf z (R j) ≤ (∑ i, (n i + r i) * degreeOf z (L i)) + D) ∧
      (∀ (w : σ → ℝ) (a : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ a i) → (∀ i, Deg w (a i) (L i)) →
        0 ≤ δ → (∀ i, δ ≤ r i * a i) →
        Deg w (∑ i, n i * a i) (∏ i, Polynomial.aeval (L i) (t i)) ∧
          Deg w ((∑ i, n i * a i) - δ) E) := by
  choose V u hv hu he using fun i =>
    one_direction (hr i) (hinj i) (hn i) (ht i) (hmonic i) (L i)
  refine ⟨(∏ i, Polynomial.aeval (L i) (t i + V i)) - ∏ i, Polynomial.aeval (L i) (t i),
    combine r L u Q, ?_, fun j _ _ h => combine_deg hu j h, ?_⟩
  · rw [add_sub_cancel]
    exact combine_sum L P t V u Q φ hp he
  · intro w a δ ha hL hδ hl
    exact direction_loss t V ht hv (fun i => (Nat.le_add_left ..).trans (hn i)) L ha hL hδ hl

end Assembly

end Consecutive.Detect
end
end FileDetectDirection

-- Runs.DetectSingle
section FileDetectSingle
section
namespace Consecutive.Detect

open MvPolynomial Finset OAI.NumberTheory.ABC.Witt
open scoped Polynomial

variable {ι σ κ F : Type*} [Field F]

theorem euclidean {n r : ℕ} {P t : F[X]} (hp : P.Monic) (hn : P.natDegree + r ≤ n)
    (ht : t.natDegree ≤ n) :
    ∃ E Q : F[X], E.natDegree ≤ n-r ∧ Q.natDegree ≤ n ∧ t + E = Q * P := by
  refine ⟨-(t %ₘ P),t /ₘ P,?_,?_,?_⟩
  · rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_modByMonic_le t hp).trans (by omega)
  · rw [Polynomial.natDegree_divByMonic _ hp]
    omega
  · rw [← sub_eq_add_neg, sub_eq_iff_eq_add, mul_comm, add_comm]
    exact (Polynomial.modByMonic_add_div ..).symm

variable [Fintype ι] [Fintype κ]

theorem single_directions {r n : ι → ℕ} (L : ι → MvPolynomial σ F)
    (P t : ι → F[X]) (Q φ : κ → MvPolynomial σ F)
    (hp : (∏ i, Polynomial.aeval (L i) (P i)) = ∑ j, Q j * φ j)
    (hmonic : ∀ i, (P i).Monic) (ht : ∀ i, (t i).natDegree ≤ n i)
    (hn : ∀ i, (P i).natDegree + r i ≤ n i) :
    ∃ E : MvPolynomial σ F, ∃ R : κ → MvPolynomial σ F,
      ((∏ i, Polynomial.aeval (L i) (t i)) + E = ∑ j, R j * φ j) ∧
      (∀ j z D, degreeOf z (Q j) ≤ D →
        degreeOf z (R j) ≤ (∑ i, n i * degreeOf z (L i)) + D) ∧
      (∀ (w : σ → ℝ) (a : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ a i) → (∀ i, Deg w (a i) (L i)) →
        0 ≤ δ → (∀ i, δ ≤ r i * a i) →
        Deg w (∑ i, n i * a i) (∏ i, Polynomial.aeval (L i) (t i)) ∧
          Deg w ((∑ i, n i * a i) - δ) E) := by
  choose V u hv hu he using fun i => euclidean (hmonic i) (hn i) (ht i)
  let U := ∏ i, Polynomial.aeval (L i) (u i)
  refine ⟨(∏ i, Polynomial.aeval (L i) (t i + V i)) - ∏ i, Polynomial.aeval (L i) (t i),
    fun j => U * Q j, ?_, ?_, ?_⟩
  · rw [add_sub_cancel]
    simp_rw [he, map_mul, Finset.prod_mul_distrib, hp, Finset.mul_sum, mul_assoc]
    rfl
  · intro j z D hd
    exact (degreeOf_mul_le ..).trans (Nat.add_le_add ((degreeOf_prod_le ..).trans
      (sum_le_sum fun i _ => degreeOf_aeval_le z (L i) (hu i))) hd)
  · intro w a δ ha hL hδ hl
    exact direction_loss t V ht hv (fun i => (Nat.le_add_left ..).trans (hn i)) L ha hL hδ hl

end Consecutive.Detect
end
end FileDetectSingle

-- Runs.DetectCore
section FileDetectCore
section
namespace Consecutive.Detect

open Finset

section Signed

def raw (x : ℤ) (n : ℕ) : ℤ := ∏ i ∈ range n, (x + 1 + i)

theorem raw_add (x : ℤ) (n m : ℕ) :
    raw x (n + m) = raw x n * raw (x + n) m := by
  rw [raw, prod_range_add, raw, raw]
  congr 1
  exact prod_congr rfl fun i _ => by push_cast; ring

theorem raw_subinterval {x y : ℤ} {j n : ℕ} (hleft : x ≤ y) (hright : y + j ≤ x + n) :
    raw y j ∣ raw x n := by
  let a := (y-x).toNat
  have hx : x + a = y := by dsimp [a]; omega
  have hn : n = a + (j + (n-a-j)) := by omega
  nth_rw 1 [hn]
  rw [raw_add, hx, raw_add]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

def core (x : ℤ) (n e : ℕ) : ℤ := raw (x + e) (n - 2*e)

theorem core_dvd (x : ℤ) {n e : ℕ} (he : 2*e ≤ n) {u : ℤ} (hu : |u| ≤ e) :
    core x n e ∣ raw (x+u) n := by
  rw [abs_le] at hu
  exact raw_subinterval (by omega) (by omega)

theorem core_prod_dvd {ι : Type*} (s : Finset ι) (x : ι → ℤ) (n e : ι → ℕ)
    (he : ∀ i ∈ s, 2*e i ≤ n i) (u : ι → ℤ) (hu : ∀ i ∈ s, |u i| ≤ e i) :
    (∏ i ∈ s, core (x i) (n i) (e i)) ∣ ∏ i ∈ s, raw (x i + u i) (n i) :=
  prod_dvd_prod_of_dvd _ _ (fun i hi => core_dvd _ (he i hi) (hu i hi))

end Signed

section Normalized

def binom (x n : ℕ) : ℕ := (x+n).choose n

@[simp] theorem binom_pos (x n : ℕ) : 0 < binom x n := Nat.choose_pos (by omega)

theorem factorial_mul_binom (x n : ℕ) :
    n.factorial * binom x n = (x+1).ascFactorial n :=
  (Nat.ascFactorial_eq_factorial_mul_choose ..).symm

theorem binom_eq_multichoose (R : Type*) [CommRing R] [BinomialRing R] (x n : ℕ) :
    (binom x n : R) = Ring.multichoose ((x : R)+1) n := by
  rw [Ring.multichoose_eq, add_right_comm, add_sub_cancel_right, ← Nat.cast_add,
    Ring.choose_natCast, binom]

theorem binom_concat (x a b : ℕ) :
    binom x (a+b) * (a+b).choose b = binom x a * binom (x+a) b := by
  rw [binom, Nat.choose_mul (show b ≤ a+b by omega)]
  rw [Nat.add_sub_cancel, ← add_assoc, Nat.add_sub_cancel, binom, binom, mul_comm]

private theorem choose_dvd {i j n : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    j.choose i ∣ n.lcmUpto := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.choose_pos hi).ne'
    (Nat.lcmUpto_ne_zero n)).mp
  intro p hp
  rw [Nat.factorization_lcmUpto n hp]
  exact Nat.factorization_choose_le_log.trans (Nat.log_mono_right hj)

theorem binom_subinterval {x y j n : ℕ} (hleft : x ≤ y) (hright : y + j ≤ x + n) :
    binom y j ∣ n.lcmUpto ^ 2 * binom x n := by
  let a := y-x
  let b := n-a-j
  have ha : x+a = y := Nat.add_sub_of_le hleft
  have hn : a+(j+b) = n := by dsimp [a,b]; omega
  have hsplit : binom y j ∣ binom x n * (n.choose (j+b) * (j+b).choose b) := by
    rw [← hn, ← mul_assoc, binom_concat, ha, mul_assoc, binom_concat]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [mul_comm, sq]
  exact hsplit.trans (mul_dvd_mul_left _ (mul_dvd_mul
    (choose_dvd (by omega) le_rfl) (choose_dvd (by omega) (by omega))))

def strip (a b : ℕ) : ℕ := a / a.gcd b

theorem strip_mul (a b : ℕ) : strip a b * a.gcd b = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left a b)

theorem strip_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : 0 < strip a b :=
  Nat.pos_of_ne_zero fun h => by simpa [h, ha.ne] using strip_mul a b

theorem strip_dvd (a b : ℕ) : strip a b ∣ a := ⟨_, (strip_mul a b).symm⟩

theorem strip_dvd_of_dvd_mul {a b c : ℕ} (ha : 0 < a) (h : a ∣ b * c) :
    strip a b ∣ c := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact h

def binomCore (x n h : ℕ) : ℕ := strip (binom (x+h) (n-2*h)) (n.lcmUpto ^ 2)

@[simp] theorem binomCore_pos (x n h : ℕ) : 0 < binomCore x n h :=
  strip_pos (binom_pos ..) _

theorem binomCore_dvd {x X n h : ℕ} (hh : 2*h ≤ n) (hX : X ≤ x+h) (hx : x ≤ X+h) :
    binomCore x n h ∣ binom X n :=
  strip_dvd_of_dvd_mul (binom_pos ..) (binom_subinterval hX (by omega))

theorem binomCore_target {x X n h : ℕ} (hh : 2*h ≤ n) (hX : X ≤ x+h) (hx : x ≤ X+h)
    (d y m B : ℕ) :
    d * (binomCore x n h * y^m) ∣ d * (B * binom X n * y^m) :=
  mul_dvd_mul_left _ (mul_dvd_mul_right (dvd_mul_of_dvd_right (binomCore_dvd hh hX hx) _) _)

theorem normalized_center {x X k : ℕ} (hX : X ≤ x+k) (hx : x ≤ X+k) (hx' : 2*k+1 ≤ X) :
    binom x k ∣ (4*k+1).lcmUpto ^ 2 * binom (X-(2*k+1)) (4*k+1) :=
  binom_subinterval (by omega) (by omega)

theorem normalized_center_both {x X k b z : ℕ} (hX : X ≤ x+k) (hx : x ≤ X+k)
    (hx' : 2*k+1 ≤ X) (h : binom x k ∣ b*z) (B : ℕ) :
    let D := strip (binom x k) b
    let L := (4*k+1).lcmUpto ^ 2
    D ∣ L * (B * binom (X-(2*k+1)) (4*k+1)) ∧ D ∣ L*z := by
  dsimp
  rw [mul_left_comm]
  exact ⟨dvd_mul_of_dvd_right ((strip_dvd ..).trans (normalized_center hX hx hx')) _,
    dvd_mul_of_dvd_right (strip_dvd_of_dvd_mul (binom_pos ..) h) _⟩

end Normalized

end Consecutive.Detect
end
end FileDetectCore

-- Runs.DetectHeight
section FileDetectHeight
section
namespace Consecutive.Detect

open Finset Real

theorem log_near {x z : ℤ} (hx : x ≠ 0) (hz : 2 * |z - x| ≤ |x|) :
    z ≠ 0 ∧ |log z - log x| ≤ log 2 := by
  have h1 := abs_sub_abs_le_abs_sub z x
  have h2 := abs_sub_abs_le_abs_sub x z
  rw [abs_sub_comm x z] at h2
  have h₁ : |(z:ℝ)| ≤ 2 * |(x:ℝ)| := by
    exact_mod_cast (show |z| ≤ 2 * |x| by omega)
  have h₂ : |(x:ℝ)| ≤ 2 * |(z:ℝ)| := by
    exact_mod_cast (show |x| ≤ 2 * |z| by omega)
  have hx' : 0 < |(x:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx)
  have hz' : 0 < |(z:ℝ)| := by linarith
  have a := log_le_log hz' h₁
  have b := log_le_log hx' h₂
  rw [log_mul (by norm_num) hx'.ne', log_abs, log_abs] at a
  rw [log_mul (by norm_num) hz'.ne', log_abs, log_abs] at b
  exact ⟨Int.cast_ne_zero.mp (abs_pos.mp hz'), abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem log_product_error {ι : Type*} (s : Finset ι) (z : ι → ℤ) (a d : ι → ℝ)
    (h : ∀ i ∈ s, z i ≠ 0 ∧ |log (z i) - a i| ≤ d i) :
    (∏ i ∈ s, z i) ≠ 0 ∧ |log (∏ i ∈ s, z i : ℤ) - ∑ i ∈ s, a i| ≤ ∑ i ∈ s, d i := by
  refine ⟨prod_ne_zero_iff.mpr (fun i hi => (h i hi).1), ?_⟩
  rw [Int.cast_prod, log_prod (fun i hi => Int.cast_ne_zero.mpr (h i hi).1),
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun i hi => (h i hi).2

theorem raw_error {x u : ℤ} {n e : ℕ} (hx : x ≠ 0)
    (hlarge : 2 * (e + (n : ℤ)) ≤ |x|) (hu : |u| ≤ e) :
    raw (x+u) n ≠ 0 ∧ |log (raw (x+u) n) - n * log x| ≤ n * log 2 := by
  have hf (i : ℕ) (hi : i ∈ range n) :
      x+u+1+i ≠ 0 ∧ |log (x+u+1+i : ℤ) - log x| ≤ log 2 := by
    have hi' := mem_range.mp hi
    apply log_near hx
    rw [abs_le] at hu
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by omega, by omega⟩) (by decide : (0:ℤ) ≤ 2)).trans hlarge
  simpa only [raw, sum_const, card_range, nsmul_eq_mul] using
    log_product_error (range n) (fun i => x+u+1+i) (fun _ => log x) (fun _ => log 2) hf

theorem core_error {x : ℤ} {n e : ℕ} (hx : x ≠ 0)
    (hlarge : 2 * (e + (n : ℤ)) ≤ |x|) (he : 2*e ≤ n) :
    core x n e ≠ 0 ∧
    |log (core x n e) - (n-2*(e:ℝ)) * log x| ≤ n * log 2 := by
  have h := raw_error (u := e) (n := n-2*e) (e := e) hx (by omega) (by simp)
  rw [Nat.cast_sub he, Nat.cast_mul, Nat.cast_ofNat] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (by simp) (log_nonneg (by norm_num)))⟩

theorem target_and_core {ι : Type*} (s : Finset ι) (x u : ι → ℤ) (n e : ι → ℕ)
    (hx : ∀ i ∈ s, x i ≠ 0) (hlarge : ∀ i ∈ s, 2 * (e i + (n i : ℤ)) ≤ |x i|)
    (he : ∀ i ∈ s, 2 * e i ≤ n i) (hu : ∀ i ∈ s, |u i| ≤ e i) :
    let target := ∏ i ∈ s, raw (x i + u i) (n i)
    let common := ∏ i ∈ s, core (x i) (n i) (e i)
    let mass := ∑ i ∈ s, n i * log (x i)
    let loss := 2 * ∑ i ∈ s, e i * log (x i)
    let err := ∑ i ∈ s, n i * log 2
    common ∣ target ∧ target ≠ 0 ∧ common ≠ 0 ∧
      |log target - mass| ≤ err ∧ |log common - (mass-loss)| ≤ err := by
  dsimp only
  have ht := log_product_error s (fun i => raw (x i + u i) (n i))
    (fun i => n i * log (x i)) (fun i => n i * log 2)
    (fun i hi => raw_error (hx i hi) (hlarge i hi) (hu i hi))
  have hc := log_product_error s (fun i => core (x i) (n i) (e i))
    (fun i => (n i - 2*(e i : ℝ)) * log (x i)) (fun i => n i * log 2)
    (fun i hi => core_error (hx i hi) (hlarge i hi) (he i hi))
  refine ⟨core_prod_dvd s x n e he u hu, ht.1, hc.1, ht.2, ?_⟩
  simpa only [sub_mul, mul_assoc, sum_sub_distrib, mul_sum] using hc.2

end Consecutive.Detect
end
end FileDetectHeight
