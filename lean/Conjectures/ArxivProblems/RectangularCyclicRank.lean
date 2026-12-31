import Mathlib
import Conjectures.ArxivProblems.RectangularCyclicRank.Estimate
import Conjectures.ArxivProblems.RectangularCyclicRank.Diagrams

/-!
# A sharp rank theorem for two shifts

This independently derived extremum arose while counting the marked
points of systems of equations for Problem 4 of Goryainov, Masley and
Shalaginov, arXiv:2102.03822v3, page 3. It applies to evaluation vectors
and also to nonreduced examples. The extremizers here work even over
the smallest finite fields. This is a separate result and does not
claim the full Paley classification.

The numerical expression is related to the gonality function of
Cools, D'Adderio, Jensen and Panizzut, arXiv:1709.07254v1, §5,
Theorem 26 on irreducible curves on the quadric. The argument below
is linear algebra and does not invoke that theorem. It treats one
rectangular measurement and constructs the exact largest dimension.
-/

/-! Matching the dimension bound over every field. -/

noncomputable section
namespace RectangularRank

open Polynomial Finset Module

variable {K : Type*} [Field K]

variable {a b k u v : ℕ}

/-- The possible inner rectangles. -/
def choices (a b k : ℕ) : Finset (ℕ × ℕ) :=
  ((range (b+1)) ×ˢ (range (a+1))).filter fun c => k ≤ c.1*c.2 + 1

/-- Largest possible excess of the whole dimension over the visible rank. -/
def loss (a b k : ℕ) : ℕ :=
  (choices a b k).sup fun c => (b-c.1)*(a-c.2)

theorem feasible : (u,v) ∈ choices a b k ↔ u ≤ b ∧ v ≤ a ∧ k ≤ u*v+1 := by
  simp [choices, and_assoc]

theorem loss_bound (hu : u ≤ b) (h : k ≤ u*v+1) :
    (b-u)*(a-v) ≤ loss a b k := by
  by_cases hv : v ≤ a
  · exact Finset.le_sup (f := fun c : ℕ × ℕ => (b-c.1)*(a-c.2))
      (feasible.mpr ⟨hu,hv,h⟩)
  simp [Nat.sub_eq_zero_of_le (le_of_not_ge hv)]

theorem no_loss (hk : a*b+1 < k) : loss a b k = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  rintro ⟨u,v⟩ ht
  obtain ⟨hu,hv,h⟩ := feasible.mp ht
  have := Nat.mul_le_mul hu hv
  rw [mul_comm b] at this
  omega

theorem optimum (hk : 2 ≤ k) (h : k ≤ a*b+1) :
    ∃ u v h : ℕ, u ≤ b ∧ 0 < v ∧ v ≤ a ∧ h < u ∧ (v = 1 → h = 0) ∧
      h + k = u*v + 1 ∧ loss a b k = (b-u)*(a-v) := by
  have ne : (choices a b k).Nonempty :=
    ⟨(b,a),feasible.mpr ⟨le_rfl,le_rfl,by rwa [mul_comm]⟩⟩
  obtain ⟨⟨u,w⟩,hw,hmax⟩ := Finset.exists_mem_eq_sup _ ne
    (fun c : ℕ × ℕ => (b-c.1)*(a-c.2))
  change loss a b k = (b-u)*(a-w) at hmax
  obtain ⟨hu,hw',huw⟩ := feasible.mp hw
  have hu₀ : 0 < u := by
    by_contra! hu₀
    rw [Nat.eq_zero_of_le_zero hu₀,zero_mul] at huw
    omega
  have hw₀ : 0 < w := by
    by_contra! hw₀
    rw [Nat.eq_zero_of_le_zero hw₀,mul_zero] at huw
    omega
  by_cases hs : k ≤ u+1
  · have h' : k ≤ (k-1)*1+1 := by omega
    refine ⟨k-1,1,0,by omega,by omega,by omega,by omega,fun _ => rfl,by omega,?_⟩
    exact le_antisymm (hmax.le.trans (Nat.mul_le_mul (by omega) (by omega)))
      (loss_bound (by omega) h')
  have ex : ∃ v : ℕ, k ≤ u*v+1 := ⟨w,huw⟩
  let v := Nat.find ex
  have h₁ : k ≤ u*v+1 := Nat.find_spec ex
  have h₂ : v ≤ w := Nat.find_min' ex huw
  have h₃ : 1 < v := by
    by_contra! hv
    have := Nat.mul_le_mul_left u hv
    omega
  have h₄ : ¬ k ≤ u*(v-1)+1 := Nat.find_min ex (by change v-1 < v; omega)
  rw [Nat.mul_sub,mul_one] at h₄
  refine ⟨u,v,u*v+1-k,hu,by omega,by omega,by omega,by omega,by omega,?_⟩
  exact le_antisymm (hmax.le.trans (Nat.mul_le_mul_left _ (by omega)))
    (loss_bound hu h₁)

theorem diagram (ha : 0 < a) (hb : 0 < b) (hk : 2 ≤ k)
    (hbox : k ≤ (a+1)*(b+1)) (K : Type*) [Field K] :
    ∃ d : Board a b, d.cells.card = (a+1)*(b+1)-k+loss a b k ∧
      finrank K (rect K (d.word K) (a+1) b) ≤ (a+1)*(b+1)-k := by
  rcases lt_or_ge (a*b+1) k with h|h
  · rw [no_loss h, add_zero]
    have small : (a+1)*(b+1)-k ≤ a*b := by
      have q : a*b+1 ≥ a+b := by nlinarith [Nat.mul_le_mul ha hb]
      rw [Nat.succ_mul, Nat.mul_succ a]
      omega
    let d := Board.small ha hb ((a+1)*(b+1)-k)
    have e := Board.small_count ha hb _ small
    refine ⟨d,e,?_⟩
    exact (Submodule.finrank_le _).trans_eq ((d.dimension K).trans e)
  obtain ⟨u,v,t,hu,hv,hv',hl,hv₁,ht,he⟩ := optimum hk h
  let d := Board.large ha hb hl hu v
  have dim : d.cells.card + k = (a+1)*(b+1)+(b-u)*(a-v) :=
    Board.shape_area ha hb hl hu hv hv' hv₁ ht
  have miss := Board.large_missed ha hb hl hu hv hv' K
  change finrank K (rect K (d.word K) (a+1) b) + (b-u)*(a-v) ≤ d.cells.card at miss
  exact ⟨d, by omega, by omega⟩

/-- Dimension bound in terms of the actual visible rank, under a lower
bound on the number of linear relations. -/
theorem estimate {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : ℕ → ℕ → V} {s t : V →ₗ[K] V} (hs : ∀ r j, s (f r j) = f (r+1) j)
    (ht : ∀ r j, t (f r j) = f r (j+1))
    (hgen : Submodule.span K {v | ∃ r j, j ≤ b ∧ f r j = v} = ⊤)
    (hb : 0 < b) (h : FreeAt (edge K f a b) b)
    (hr : finrank K (rect K f (a+1) b) + k ≤ (a+1)*(b+1)) :
    finrank K V ≤ finrank K (rect K f (a+1) b) + loss a b k := by
  obtain ⟨u,v,hu,hk,d⟩ := bonus_witness hs ht hgen hb h
  exact d.trans (Nat.add_le_add_left (loss_bound hu (show k ≤ u*v+1 by omega)) _)

end RectangularRank

end

open Polynomial Finset Module RectangularRank

/-- Sharp dimension loss from one rectangle, including finite-support extremizers. -/
theorem Conjectures.ArxivProblems.RectangularCyclicRank :
  (by
  classical
  exact ∀ (K : Type) [Field K] (a b k : ℕ), 0 < a → 0 < b → 2 ≤ k →
    k ≤ (a+1)*(b+1) →
    let L := (((Finset.range (b+1)) ×ˢ (Finset.range (a+1))).filter
      fun c => k ≤ c.1*c.2 + 1).sup fun c => (b-c.1)*(a-c.2)
    let R := (a+1)*(b+1)-k
    let valid := fun {V : Type} [AddCommGroup V] [Module K V] (f : ℕ → ℕ → V) =>
      let H := fun i : ℕ => Submodule.span K {v | ∃ r j, r < i ∧ j ≤ b ∧ f r j = v}
      let E := fun p : Polynomial K => p.natDegree ≤ b ∧
        (∑ j ∈ Finset.range (b+1), p.coeff j • f a j) ∈ H a
      (∃ s t : V →ₗ[K] V, (∀ i j, s (f i j) = f (i+1) j) ∧
        (∀ i j, t (f i j) = f i (j+1))) ∧
      Submodule.span K {v | ∃ r j, j ≤ b ∧ f r j = v} = ⊤ ∧
      (∃ p, E p ∧ p.natDegree = b) ∧
      (∀ g : Polynomial K, (∀ p, E p → g ∣ p) → IsUnit g) ∧
      Module.finrank K (H (a+1)) = R
    (∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
       (f : ℕ → ℕ → V), valid f → Module.finrank K V ≤ R+L) ∧
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
       (f : ℕ → ℕ → V), valid f ∧ Module.finrank K V = R+L ∧
         ∀ i j, 2*a ≤ i ∨ 2*b ≤ j → f i j = 0)) := by
  classical
  intro K _ a b k ha hb hk hbox L R valid
  have publicEdge {V : Type} [AddCommGroup V] [Module K V] (f : ℕ → ℕ → V)
      (p : K[X]) :
      p ∈ edge K f a b ↔ p.natDegree ≤ b ∧
        (∑ j ∈ range (b+1), p.coeff j • f a j) ∈ rect K f a b := by
    rw [edge_iff, row_apply]
  constructor
  · intro V _ _ _ f hv
    obtain ⟨⟨s,t,hs,ht⟩,gen,⟨p,hp,hdeg⟩,divs,rank⟩ := hv
    have fre : FreeAt (edge K f a b) b := by
      refine ⟨⟨p,(publicEdge f p).mpr hp,?_,hdeg⟩,?_⟩
      · intro hz
        rw [hz,natDegree_zero] at hdeg
        omega
      exact fun g hg => divs g fun q hq => hg q ((publicEdge f q).mpr hq)
    change finrank K (rect K f (a+1) b) = R at rank
    have cost := estimate (k := k) hs ht gen hb fre (by rw [rank]; unfold R; omega)
    rw [rank] at cost
    exact cost
  · obtain ⟨d,dim,small⟩ := diagram ha hb hk hbox K
    let V := d.Space K
    let f := d.word K
    have area : finrank K V = R + loss a b k := (d.dimension K).trans dim
    change finrank K (rect K f (a+1) b) ≤ R at small
    have cost : finrank K V ≤ finrank K (rect K f (a+1) b) + loss a b k :=
      estimate (d.shift₁ K) (d.shift₂ K) (d.spans K) hb (d.free K) (by
        change finrank K (rect K f (a+1) b) + k ≤ _
        unfold R at small
        omega)
    have rank : finrank K (rect K f (a+1) b) = R := by omega
    refine ⟨V,inferInstance,inferInstance,inferInstance,f,?_,area,?_⟩
    · obtain ⟨⟨p,hp,_,hd⟩,divs⟩ := d.free K
      exact ⟨⟨d.step₁ K,d.step₂ K,d.shift₁ K,d.shift₂ K⟩,d.spans K,
        ⟨p,(publicEdge f p).mp hp,hd⟩,
        fun g hg => divs g fun q hq => hg q ((publicEdge f q).mp hq), rank⟩
    rintro i j (hi|hj)
    · exact d.far K hi _
    · exact d.high K hj _
