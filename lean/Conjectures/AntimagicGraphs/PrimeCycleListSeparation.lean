import Mathlib

/- SPDX-License-Identifier: Apache-2.0

Separating weighted sums on any number of prime cycles.

Hefetz, Saluz and Tran, doi:10.1002/jgt.20466, §5 of the authors'
manuscript, ask about arbitrary odd multiplicity. We prove a list
selection theorem for every multiplicity. Key steps are transfer by
Lagrange moments, passage to distinct conjugates in characteristic
zero and successive reductions by translations in characteristic p.
-/

namespace PrimeBlocks
open Finset Equiv Equiv.Perm
noncomputable section
open scoped Classical

variable {n : ℕ}
abbrev Positions (n : ℕ) := Σ i : Fin n, Fin i.val
abbrev PermN (n : ℕ) := Perm (Fin n)
def parity (σ : PermN n) : ℤ := (sign σ : ℤˣ)

lemma square (σ : PermN n) : parity σ * parity σ = 1 := by
  exact congrArg (fun u : ℤˣ => (u : ℤ)) (Int.units_mul_self (sign σ))

def twist (σ ρ : PermN n) := σ * ρ * σ⁻¹
def orbit (ρ : PermN n) : Finset (PermN n) := univ.image fun σ => twist σ ρ

lemma twist_twist (σ τ ρ : PermN n) : twist σ (twist τ ρ) = twist (σ * τ) ρ := by
  simp [twist,mul_assoc]

lemma stable {ρ s : PermN n} (σ : PermN n) (h : s ∈ orbit ρ) : twist σ s ∈ orbit ρ := by
  obtain ⟨τ,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨σ*τ,mem_univ _,(twist_twist _ _ _).symm⟩


lemma twist_pow (σ s : PermN n) (j : ℕ) (i : Fin n) :
    ((twist σ s)^j) (σ i) = σ ((s^j) i) := by
  simp [twist,conj_pow]

lemma twist_period {p : ℕ} {u : PermN n} (h : u^p = 1) (s : PermN n) :
    Function.IsPeriodicPt (twist u) p s := by
  have powers (k : ℕ) : (twist u)^[k] s = twist (u^k) s := by
    induction k with
    | zero => simp [twist]
    | succ k ih => rw [Function.iterate_succ_apply',ih,twist_twist,pow_succ']
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [powers,h]
  simp [twist]

open Function in
/-- A finite sum invariant under an operator of prime period
reduces in characteristic p to its fixed terms. -/
lemma fixed_sum {α : Type} {p : ℕ} {R : Type} [CommRing R] [CharP R p] (hp : p.Prime) (r : α → α)
    (period : ∀ x,IsPeriodicPt r p x) (F : α → R)
    (A : Finset α) (inv : ∀ x ∈ A,F (r x) = F x) (closed : ∀ x ∈ A,r x ∈ A) :
    ∑ x ∈ A,F x = ∑ x ∈ A with r x = x,F x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases all : ∀ x ∈ A,r x = x
    · rw [filter_true_of_mem all]
    push Not at all
    obtain ⟨x,hx,nx⟩ := all
    let d := minimalPeriod r x
    have dp : 0 < d := (period x).minimalPeriod_pos hp.pos
    have last : r^[d] x = x := isPeriodicPt_minimalPeriod r x
    have divides : p ∣ d := by
      rcases (Nat.dvd_prime hp).mp (period x).minimalPeriod_dvd with e|e
      · change d = 1 at e
        rw [e,iterate_one] at last
        contradiction
      exact e.symm.dvd
    let C := (range d).image fun i => r^[i] x
    have base : x ∈ C := mem_image.mpr ⟨0,mem_range.mpr dp,rfl⟩
    have sub : C ⊆ A := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact Set.MapsTo.iterate (show Set.MapsTo r (A : Set α) A from fun {_} => closed _) i hx
    have canc : ∑ z ∈ C,F z = 0 := by
      have inj : Set.InjOn (fun i => r^[i] x) ↑(range d) :=
        iterate_injOn_Iio_minimalPeriod.mono (fun _ hi => mem_range.mp hi)
      have iter (i : ℕ) : r^[i] x ∈ A :=
        Set.MapsTo.iterate (show Set.MapsTo r (A : Set α) A from fun {_} => closed _) i hx
      unfold C
      rw [sum_image inj]
      have const (i : ℕ) : F (r^[i] x) = F x := by
        induction i with
        | zero => rfl
        | succ i hi => rw [iterate_succ_apply',inv _ (iter i),hi]
      simp_rw [const,sum_const,card_range,nsmul_eq_mul,(CharP.cast_eq_zero_iff R p _).mpr divides,
        zero_mul]
    have ri : Injective r := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      intro a b he
      have ha : r^[p] a = a := period a
      have hb : r^[p] b = b := period b
      rw [hm,iterate_succ_apply,he] at ha
      rw [hm,iterate_succ_apply] at hb
      exact ha.symm.trans hb
    have back (z) (hz : r z ∈ C) : z ∈ C := by
      obtain ⟨i,hi,e⟩ := mem_image.mp hz
      have lt := mem_range.mp hi
      rcases i with _ | i
      · refine mem_image.mpr ⟨d-1,mem_range.mpr (by omega),ri ?_⟩
        rw [← iterate_succ_apply' r,show (d-1).succ = d by omega,last]
        exact e
      · rw [iterate_succ_apply'] at e
        exact mem_image.mpr ⟨i,mem_range.mpr (by omega),ri e⟩
    have nfix (z) (hz : z ∈ C) (e : r z = z) : False := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      rw [← iterate_succ_apply' r,iterate_succ_apply] at e
      exact nx (ri.iterate i e)
    have sm : A \ C ⊂ A := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 base⟩
    have eq : (A \ C).filter (fun z => r z = z) = A.filter (fun z => r z = z) := by
      ext z
      simp only [mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun e => nfix z e h.2⟩,h.2⟩⟩
    have h := ih (A \ C) sm (fun z hz => inv z (mem_sdiff.mp hz).1) (fun z hz => mem_sdiff.mpr
      ⟨closed _ (mem_sdiff.mp hz).1,fun e => (mem_sdiff.mp hz).2 (back z e)⟩)
    rw [← sum_sdiff sub,canc,add_zero,h,eq]



section Vandermonde
variable {R S : Type} [CommRing R] [CommRing S]

def D (y : Fin n → R) : R := (Matrix.vandermonde y).det

lemma D_perm (σ : PermN n) (y : Fin n → R) :
    D (y ∘ σ) = (parity σ:R) * D y := by
  exact Matrix.det_permute σ (Matrix.vandermonde y)

lemma D_add (y : Fin n → R) (r : R) : D (fun i => y i + r) = D y := by
  simp only [D,Matrix.det_vandermonde,add_sub_add_right_eq_sub]

lemma map_D (f : R →+* S) (y : Fin n → R) : f (D y) = D (f ∘ y) := by
  simp only [D,Matrix.det_vandermonde,map_prod,map_sub,Function.comp_apply]

lemma D_ne [IsDomain R] (y : Fin n → R) : D y ≠ 0 ↔ Function.Injective y :=
  Matrix.det_vandermonde_ne_zero_iff

lemma D_zero [IsDomain R] {y : Fin n → R} (bad : ¬ Function.Injective y) : D y = 0 :=
  not_ne_iff.mp (mt (D_ne y).mp bad)

lemma D_expand (y : Fin n → R) :
    D y = ∑ σ : PermN n,(parity σ:R) * ∏ t : Positions n,y (σ t.1) := by
  rw [D,Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  rw [Fintype.prod_sigma]
  simp only [prod_const,card_univ,Fintype.card_fin]
  rfl

end Vandermonde

section Moments

variable {K : Type} [Field K]

def weight (v : Fin n → K) (i : Fin n) : K :=
  (∏ j ∈ univ.erase i,(v i - v j))⁻¹

lemma weight_ne {v : Fin n → K} (hv : Function.Injective v) (i) :
    weight v i ≠ 0 := by
  apply inv_ne_zero
  exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hv.ne (mem_erase.mp hj).1.symm)

open Polynomial in
lemma moment {v : Fin n → K} (hv : Function.Injective v) {m : ℕ} (hm : m < n) :
    ∑ i,weight v i * v i ^ m = if n-1 = m then 1 else 0 := by
  have h := Lagrange.coeff_eq_sum (s:=univ) (P:=(X : K[X])^m) hv.injOn
    (by rw [degree_X_pow,card_univ,Fintype.card_fin];exact_mod_cast hm)
  simpa only [card_univ,Fintype.card_fin,coeff_X_pow,eval_pow,eval_X,div_eq_inv_mul,weight]
    using h.symm

def grid (L : Fin n → Fin n → K) (F : (Fin n → K) → K) : K :=
  ∑ x : Fin n → Fin n,(∏ i,weight (L i) (x i)) * F (fun i => L i (x i))

lemma grid_powers (L : Fin n → Fin n → K) (m : Fin n → ℕ) :
    grid L (fun x => ∏ i,x i ^ m i) =
      ∏ i,∑ j,weight (L i) j * (L i j)^m i := by
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => Fin n)
    (fun i j => weight (L i) j * (L i j)^m i)]
  simp only [grid,prod_mul_distrib]

lemma grid_smul (L : Fin n → Fin n → K) (a : K) (F : (Fin n → K) → K) :
    grid L (fun x => a * F x) = a * grid L F := by
  unfold grid
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma grid_sum {α : Type} [Fintype α] (L : Fin n → Fin n → K)
    (F : α → (Fin n → K) → K) :
    grid L (fun x => ∑ t,F t x) = ∑ t,grid L (F t) := by
  simp only [grid,mul_sum]
  rw [sum_comm]


variable {T : Type} [Fintype T]

def affine (c : T → K) (A : T → Fin n → K) (x : Fin n → K) (t : T) :=
  c t + ∑ i,A t i * x i

def freq (f : T → Option (Fin n)) (j) := (univ.filter fun t => f t = j).card
def entry (c : T → K) (A : T → Fin n → K) (t : T) : Option (Fin n) → K
  | none => c t
  | some i => A t i
def chooseCoeff (c : T → K) (A : T → Fin n → K) (f : T → Option (Fin n)) :=
  ∏ t,entry c A t (f t)

lemma expand (c : T → K) (A : T → Fin n → K) (x : Fin n → K) :
    ∏ t,affine c A x t =
    ∑ f : T → Option (Fin n),chooseCoeff c A f * ∏ i,x i ^ freq f (some i) := by
  let g : Option (Fin n) → K := fun u => Option.elim u 1 x
  have eq (t) : affine c A x t = ∑ j,entry c A t j * g j := by
    rw [Fintype.sum_option]
    simp [affine,g,entry]
  simp_rw [eq]
  rw [Fintype.prod_sum (κ:=fun _ => Option (Fin n))
    (fun t j => entry c A t j * g j)]
  apply sum_congr rfl
  intro f _
  rw [prod_mul_distrib,chooseCoeff]
  congr 1
  rw [← prod_fiberwise univ f (fun t => g (f t)),Fintype.prod_option]
  have fiber (j) : (∏ t ∈ univ.filter (fun t => f t = j),g (f t)) = g j ^ freq f j := by
    rw [freq,← prod_const]
    exact prod_congr rfl fun t ht => congrArg g (mem_filter.mp ht).2
  simp_rw [fiber]
  simp [g]

lemma saturation (f : T → Option (Fin n)) (size : Fintype.card T ≤ n*(n-1))
    (h : ∀ i,n-1 ≤ freq f (some i)) :
    (∀ i,freq f (some i) = n-1) ∧ (∀ t,f t ≠ none) := by
  have total : ∑ j,freq f j = Fintype.card T := by
    simpa [freq] using sum_fiberwise univ f (fun _ => (1:ℕ))
  rw [Fintype.sum_option] at total
  have eq : ∑ _i : Fin n,(n-1) = n*(n-1) := by simp
  have le := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [eq] at le
  constructor
  · intro j
    by_contra! ne
    have strict := sum_lt_sum (s:=univ) (fun i _ => h i)
      ⟨j,mem_univ _,lt_of_le_of_ne (h j) (Ne.symm ne)⟩
    rw [eq] at strict
    omega
  · intro t ht
    have a : 0 < freq f none :=
      card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
    omega

lemma transfer (pos : 0 < n) (L M : Fin n → Fin n → K) (hL : ∀ i,Function.Injective (L i))
    (hM : ∀ i,Function.Injective (M i)) (c d : T → K) (A : T → Fin n → K)
    (size : Fintype.card T ≤ n*(n-1)) :
    grid L (fun x => ∏ t,affine c A x t) = grid M (fun x => ∏ t,affine d A x t) := by
  have toSum (v : Fin n → Fin n → K) (a : T → K) :
      grid v (fun x => ∏ t,affine a A x t) =
      ∑ f : T → Option (Fin n),chooseCoeff a A f *
        ∏ i,∑ j,weight (v i) j * (v i j)^freq f (some i) := by
    simp_rw [expand]
    rw [grid_sum v (fun f x => chooseCoeff a A f * ∏ i,x i ^ freq f (some i))]
    refine sum_congr rfl fun f _ => ?_
    rw [grid_smul,grid_powers]
  rw [toSum,toSum]
  apply sum_congr rfl
  intro f _
  by_cases full : ∀ i,n-1 ≤ freq f (some i)
  · obtain ⟨h,hn⟩ := saturation f size full
    have same : chooseCoeff c A f = chooseCoeff d A f := by
      apply prod_congr rfl
      intro t _
      cases e : f t with
      | none => exact (hn t e).elim
      | some => rfl
    rw [same]
    congr 1
    apply prod_congr rfl
    intro i _
    have lt : freq f (some i) < n := by rw [h];exact Nat.sub_lt pos one_pos
    rw [moment (hL i) lt,moment (hM i) lt]
  push Not at full
  obtain ⟨i,h⟩ := full
  have zero (v : Fin n → Fin n → K) (hv : ∀ i,Function.Injective (v i)) :
      ∏ a,∑ j,weight (v a) j * (v a j)^freq f (some a) = 0 := by
    apply prod_eq_zero (mem_univ i)
    rw [moment (hv i) (show freq f (some i) < n by omega),ite_eq_right h.ne']
  rw [zero L hL,zero M hM,mul_zero,mul_zero]

end Moments

section Determinants
variable {K : Type} [Field K]

lemma two_stairs (n : ℕ) :
    Fintype.card (Positions n ⊕ Positions n) = n*(n-1) := by
  simp only [Positions,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  rw [← mul_two,Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id_mul_two]

def experiment (A : Fin n → Fin n → K) (b : Fin n → K) (x : Fin n → K) :=
  D x * D (affine b A x)

def indices (σ τ : PermN n) (A : Fin n → Fin n → K) :
    Positions n ⊕ Positions n → Fin n → K
  | .inl t => fun i => if i = σ t.1 then 1 else 0
  | .inr t => A (τ t.1)
def origin (τ : PermN n) (b : Fin n → K) : Positions n ⊕ Positions n → K
  | .inl _ => 0
  | .inr t => b (τ t.1)

lemma exp_sum (A : Fin n → Fin n → K) (b x : Fin n → K) :
    experiment A b x =
    ∑ σ : PermN n,∑ τ : PermN n,((parity σ:K) * parity τ) *
      ∏ t,affine (origin τ b) (indices σ τ A) x t := by
  rw [experiment,D_expand,D_expand,sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [mul_sum]
  apply sum_congr rfl
  intro τ _
  rw [mul_mul_mul_comm,Fintype.prod_sum_type]
  congr 1
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro t _
    simp [indices,origin,affine,ite_mul]
  · apply prod_congr rfl
    intro t _
    rfl

lemma cast_grid (M : Fin n → Fin n → K) (A : Fin n → Fin n → K) (b : Fin n → K) :
    grid M (experiment A b) =
    ∑ σ : PermN n,∑ τ : PermN n,((parity σ:K) * parity τ) *
      grid M (fun x => ∏ t,affine (origin τ b) (indices σ τ A) x t) := by
  let term := fun σ τ (x : Fin n → K) => ((parity σ:K) * parity τ) *
    ∏ t,affine (origin τ b) (indices σ τ A) x t
  rw [show experiment A b = fun x => ∑ σ,∑ τ,term σ τ x from funext (exp_sum A b)]
  rw [grid_sum M (fun σ x => ∑ τ,term σ τ x)]
  apply sum_congr rfl
  intro σ _
  rw [grid_sum M (term σ)]
  exact sum_congr rfl fun τ _ => grid_smul _ _ _

lemma switch_grid [NeZero n] (L M : Fin n → Fin n → K) (hL : ∀ i,Function.Injective (L i))
    (hM : ∀ i,Function.Injective (M i)) (A : Fin n → Fin n → K) (b c : Fin n → K) :
    grid L (experiment A b) = grid M (experiment A c) := by
  rw [cast_grid,cast_grid]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  congr 1
  exact transfer (NeZero.pos n) L M hL hM _ _ _ (two_stairs n).le

end Determinants

section ClassSum
variable {K : Type} [Field K]

lemma sparse_sum (F : (Fin n → Fin n) → K)
    (vanish : ∀ f, ¬ Function.Injective f → F f = 0) :
    ∑ f,F f = ∑ σ : PermN n,F σ := by
  let c : PermN n → Fin n → Fin n := fun σ => σ
  have inj : Function.Injective c := fun _ _ e => Equiv.ext (congrFun e)
  rw [← sum_subset (subset_univ (univ.image c)) (f:=F),sum_image inj.injOn]
  intro f _ h
  apply vanish
  exact fun i => h (mem_image.mpr
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp i),mem_univ _,rfl⟩)


/-- Double-count rather than divide by a potentially large stabilizer. -/
lemma cancel_centralizer [CharZero K] (Z : PermN n → K) (ρ : PermN n)
    (cancel : ∑ σ : PermN n,Z (twist σ ρ) = 0) : ∑ s ∈ orbit ρ,Z s = 0 := by
  have vanishAt (s) (hs : s ∈ orbit ρ) : ∑ σ : PermN n,Z (twist σ s) = 0 := by
    obtain ⟨τ,_,rfl⟩ := mem_image.mp hs
    simp_rw [twist_twist]
    exact (Equiv.sum_comp (Equiv.mulRight τ) (fun σ => Z (twist σ ρ))).trans cancel
  have uniform (σ : PermN n) : ∑ s ∈ orbit ρ,Z (twist σ s) = ∑ s ∈ orbit ρ,Z s := by
    apply sum_nbij' (twist σ) (twist σ⁻¹) (fun _ => stable _) (fun _ => stable _)
    · intro s _
      simp [twist_twist,show ∀ s : PermN n,twist 1 s = s by simp [twist]]
    · intro s _
      simp [twist_twist,show ∀ s : PermN n,twist 1 s = s by simp [twist]]
    · intro _ _;rfl
  have h := sum_eq_zero vanishAt
  rw [sum_comm] at h
  simp_rw [uniform,sum_const,card_univ,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

end ClassSum

section Polynomials
variable {q : ℕ} (c : Fin q → ℤ)

def out {R : Type} [CommRing R] (s : PermN n) (z : Fin n → R) (i : Fin n) : R :=
  ∑ t,(c t:R) * z ((s^t.val) i)

def Z {R : Type} [CommRing R] (z : Fin n → R) (s : PermN n) := D (out c s z)

def test {R : Type} [CommRing R] (ρ : PermN n) (z : Fin n → R) :=
  D z * ∑ s ∈ orbit ρ,Z c z s

lemma map_test {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (ρ : PermN n) (z : Fin n → R) :
    f (test c ρ z) = test c ρ (f ∘ z) := by
  simp only [test,Z,map_mul,map_sum,map_D]
  congr 1
  apply sum_congr rfl
  intro s _
  congr 1
  funext i
  simp only [Function.comp_apply,out,map_sum,map_mul,map_intCast]

open Polynomial in
/-- A single formal grid with integral entries suffices. -/
lemma lift_test {p : ℕ} {ρ : PermN n} (z : Fin n → ℤ[X])
    (h : test c ρ (mapRingHom (Int.castRingHom (ZMod p)) ∘ z) ≠ 0)
    (K : Type) [Field K] [CharZero K] :
    ∃ v : Fin n → K,test c ρ v ≠ 0 := by
  have nz : test c ρ z ≠ 0 := by
    intro bad
    apply h
    rw [← map_test c (mapRingHom (Int.castRingHom (ZMod p))),bad,map_zero]
  by_contra! a
  apply nz
  apply Polynomial.map_injective (Int.castRingHom K) (Int.cast_injective (α:=K))
  apply Polynomial.funext
  intro t
  change (evalRingHom t) ((mapRingHom (Int.castRingHom K)) (test c ρ z)) = _
  rw [map_test,map_test,a,Polynomial.map_zero,eval_zero]

variable {K : Type} [Field K]

def matrixOf (K : Type) [Field K] (ρ : PermN n) (i j : Fin n) : K :=
  ∑ t,if (ρ^t.val) i = j then (c t:K) else 0

lemma affine_eq (ρ : PermN n) (b x : Fin n → K) (i : Fin n) :
    affine b (matrixOf c K ρ) x i = b i + out c ρ x i := by
  unfold affine matrixOf out
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma equivariant (ρ σ : PermN n) (z : Fin n → K) :
    experiment (matrixOf c K ρ) 0 (z ∘ σ) = D z * Z c z (twist σ ρ) := by
  have eq : affine 0 (matrixOf c K ρ) (z ∘ σ) =
      out c (twist σ ρ) z ∘ σ := by
    funext i
    simp only [affine_eq,Pi.zero_apply,zero_add,Function.comp_apply,out,twist_pow]
  rw [experiment,eq,D_perm,D_perm,mul_mul_mul_comm,← Int.cast_mul,square,
    Int.cast_one,one_mul]
  rfl

lemma common_grid (ρ : PermN n) (z : Fin n → K) :
    grid (fun _ => z) (experiment (matrixOf c K ρ) 0) =
    (∏ i,weight z i) * (D z * ∑ σ : PermN n,Z c z (twist σ ρ)) := by
  unfold grid
  rw [sparse_sum]
  · rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [Equiv.prod_comp σ (weight z)]
    exact congrArg (fun u => (∏ i,weight z i) * u) (equivariant c ρ σ z)
  intro f h
  have bad : ¬ Function.Injective (fun i => z (f i)) :=
    fun a => h (fun _ _ e => a (congrArg z e))
  simp only [experiment,D_zero bad,zero_mul,mul_zero]

/-- The class-sum criterion is independent of the cycle structure. -/
theorem lists [NeZero n] [CharZero K] (ρ : PermN n) (z : Fin n → K)
    (hz : test c ρ z ≠ 0)
    (L : Fin n → Fin n → K) (hl : ∀ i,Function.Injective (L i)) (b : Fin n → K) :
    ∃ x : Fin n → K,(∀ i,x i ∈ Set.range (L i)) ∧ Function.Injective x ∧
      Function.Injective (fun i => b i + out c ρ x i) := by
  let M := matrixOf c K ρ
  have left : D z ≠ 0 := left_ne_zero_of_mul hz
  have right : ∑ s ∈ orbit ρ,Z c z s ≠ 0 := right_ne_zero_of_mul hz
  have nz : grid L (experiment M b) ≠ 0 := by
    rw [switch_grid L (fun _ => z) hl (fun _ => (D_ne z).mp left) M b 0]
    unfold M
    rw [common_grid]
    exact mul_ne_zero (prod_ne_zero_iff.mpr (fun _ _ => weight_ne ((D_ne z).mp left) _))
      (mul_ne_zero left (mt (cancel_centralizer _ _) right))
  by_contra bad
  apply nz
  apply sum_eq_zero
  intro f _
  let x := fun i => L i (f i)
  suffices experiment M b x = 0 from mul_eq_zero_of_right _ this
  by_cases h : Function.Injective x
  · have no : ¬ Function.Injective (affine b M x) := by
      intro h'
      apply bad
      refine ⟨x,(fun _ => ⟨_,rfl⟩),h,?_⟩
      simpa only [Function.Injective,M,affine_eq] using h'
    rw [experiment,D_zero no,mul_zero]
  rw [experiment,D_zero h,zero_mul]

end Polynomials

section Blocks
open Polynomial
variable {p d : ℕ} [Fact p.Prime]

def index (p d : ℕ) [Fact p.Prime] : ZMod p × Fin d ≃ Fin (p*d) :=
  ((ZMod.finEquiv p).symm.toEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

def slot (j : ZMod p) (a : Fin d) : Fin (p*d) := index p d (j,a)

lemma slot_eq {j k : ZMod p} {a b : Fin d} :
    slot j a = slot k b ↔ j = k ∧ a = b := by
  rw [slot,slot,(index p d).injective.eq_iff,Prod.mk.injEq]

lemma slots (i : Fin (p*d)) : ∃ (j : ZMod p) (a : Fin d),slot j a = i := by
  obtain ⟨⟨j,a⟩,h⟩ := (index p d).surjective i
  exact ⟨j,a,h⟩

/-- Apply an independent permutation in each block. -/
def rows (f : Fin d → Perm (ZMod p)) : PermN (p*d) :=
  let e := index p d
  let g : Perm ((ZMod p) × Fin d) :=
    ⟨fun i => (f i.2 i.1,i.2),fun i => ((f i.2).symm i.1,i.2),
      fun i => Prod.ext ((f i.2).symm_apply_apply _) rfl,
      fun i => Prod.ext ((f i.2).apply_symm_apply _) rfl⟩
  e.symm.trans (g.trans e)

lemma rows_apply (f : Fin d → Perm (ZMod p)) (j : ZMod p) (a : Fin d) :
    rows f (slot j a) = slot (f a j) a := by
  simp only [rows,slot,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

def tr (u : Fin d → ZMod p) : PermN (p*d) := rows fun a => Equiv.addRight (u a)

lemma tr_apply (u : Fin d → ZMod p) (j : ZMod p) (a : Fin d) :
    tr u (slot j a) = slot (j+u a) a := rows_apply _ _ _

lemma tr_pow (u : Fin d → ZMod p) (k : ℕ) (j : ZMod p) (a : Fin d) :
    (tr u ^ k) (slot j a) = slot (j+(k:ZMod p)*u a) a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,ih,tr_apply,Nat.cast_succ,add_mul,one_mul,add_assoc]

lemma tr_comm (u v : Fin d → ZMod p) : Commute (tr u) (tr v) := by
  apply Equiv.ext
  intro i
  obtain ⟨j,a,rfl⟩ := slots i
  simp only [Perm.mul_apply,tr_apply,add_right_comm j (v a) (u a)]

lemma tr_period (u : Fin d → ZMod p) : tr u ^ p = 1 := by
  apply Equiv.ext
  intro i
  obtain ⟨j,a,rfl⟩ := slots i
  simp [tr_pow]

lemma tr_sign (u : Fin d → ZMod p) : (parity (tr u):ZMod p) = 1 := by
  rw [← ZMod.pow_card (parity (tr u):ZMod p),← Int.cast_pow,parity,← Units.val_pow_eq_pow_val,
    ← map_pow,tr_period,map_one,Units.val_one,Int.cast_one]

lemma D_tr (u : Fin d → ZMod p) (z : Fin (p*d) → Polynomial (ZMod p)) : D (z ∘ tr u) = D z := by
  have h := congrArg (C : ZMod p →+* Polynomial (ZMod p)) (tr_sign u)
  rw [map_intCast,map_one] at h
  rw [D_perm,h,one_mul]

/-- Formal additive cosets, one for each block. -/
def point (i : Fin (p*d)) : Polynomial (ZMod p) :=
  let x := (index p d).symm i
  X^(x.2.val+1) + C x.1

lemma point_apply (j : ZMod p) (a : Fin d) :
    point (slot j a) = X^(a.val+1) + C j := by
  simp [point,slot]

lemma point_inj : Function.Injective (point (p:=p) (d:=d)) := by
  intro i k he
  obtain ⟨j,a,rfl⟩ := slots i
  obtain ⟨l,b,rfl⟩ := slots k
  rw [point_apply,point_apply] at he
  have e := congrArg Polynomial.natDegree he
  rw [natDegree_X_pow_add_C,natDegree_X_pow_add_C] at e
  have : a = b := Fin.ext (Nat.succ.inj e)
  subst b
  rw [C_injective (add_left_cancel he)]

lemma point_tr (u : Fin d → ZMod p) (j : ZMod p) (a : Fin d) :
    point (tr u (slot j a)) = point (slot j a) + C (u a) := by
  rw [tr_apply,point_apply,point_apply,map_add,add_assoc]

def rho (p d : ℕ) [Fact p.Prime] : PermN (p*d) := tr (fun _ => 1)

lemma rho_pow (k : ℕ) (j : ZMod p) (a : Fin d) :
    (rho p d ^ k) (slot j a) = slot (j+(k:ZMod p)) a := by
  rw [rho,tr_pow,mul_one]

def block (i : Fin (p*d)) := ((index p d).symm i).2

lemma block_slot (j : ZMod p) (a : Fin d) : block (slot j a) = a := by
  simp [block,slot]

lemma point_shift (u : Fin d → ZMod p) (i : Fin (p*d)) :
    point (tr u i) = point i + C (u (block i)) := by
  obtain ⟨j,a,rfl⟩ := slots i
  rw [block_slot,point_tr]

lemma fixed_iff (s u : PermN n) : twist u s = s ↔ Commute s u := by
  rw [twist,mul_inv_eq_iff_eq_mul]
  exact eq_comm

lemma follow {s : PermN (p*d)} (h : Commute s (rho p d)) (k : ℕ) (j : ZMod p) (a : Fin d) :
    (s^k) (slot j a) = tr (fun _ => j) ((s^k) (slot 0 a)) := by
  have eq : rho p d ^ j.val = tr (fun _ => j) := by
    apply Equiv.ext
    intro i
    obtain ⟨l,b,rfl⟩ := slots i
    rw [rho_pow,ZMod.natCast_zmod_val,tr_apply]
  have t := (h.pow_left k).pow_right j.val
  rw [eq] at t
  have e := congrArg (fun u : PermN (p*d) => u (slot 0 a)) t.eq
  simpa only [Perm.mul_apply,tr_apply,zero_add] using e

lemma stay {s : PermN (p*d)} (h : Commute s (rho p d)) (k : ℕ) (j : ZMod p) (a : Fin d) :
    block ((s^k) (slot j a)) = block ((s^k) (slot 0 a)) := by
  rw [follow h k j]
  obtain ⟨l,b,e⟩ := slots ((s^k) (slot 0 a))
  rw [← e,tr_apply,block_slot,block_slot]

variable (c : Fin p → ℤ)

def mass : ZMod p := ∑ t,(c t:ZMod p)

lemma mass_ne (hc : ¬ (p:ℤ) ∣ ∑ t,c t) : mass c ≠ 0 := by
  rw [mass,← Int.cast_sum,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hc

lemma conjugate (s : PermN (p*d)) (u : Fin d → ZMod p) (i : Fin (p*d)) :
    out c (twist (tr u) s) point (tr u i) =
      out c s point i + C (∑ t,(c t:ZMod p) * u (block ((s^t.val) i))) := by
  simp only [out,twist_pow,point_shift,mul_add,sum_add_distrib,map_sum,map_mul,map_intCast]

/-- First symmetry, valid on the full conjugacy class. -/
lemma uniform (s : PermN (p*d)) :
    Z c point (twist (rho p d) s) = Z c point s := by
  have eq : out c (twist (rho p d) s) point ∘ tr (fun _ : Fin d => (1:ZMod p)) =
      fun i => out c s point i + C (mass c) := by
    funext i
    simp only [Function.comp_apply,rho,conjugate,mul_one,mass]
  unfold Z
  rw [← D_tr (fun _ : Fin d => (1:ZMod p)) (out c (twist (rho p d) s) point),eq,D_add]

lemma slope {s : PermN (p*d)} (h : Commute s (rho p d)) (j : ZMod p) (a : Fin d) :
    out c s point (slot j a) = out c s point (slot 0 a) + C (mass c * j) := by
  unfold out
  apply Eq.trans (b := ∑ t,(c t:Polynomial (ZMod p)) * (point ((s^t.val) (slot 0 a)) + C j))
  · apply sum_congr rfl
    intro t _
    rw [follow h t.val j,point_shift]
  simp only [mass,mul_add,sum_add_distrib,← sum_mul,map_mul,map_sum,map_intCast]

/-- A change of coset representatives just permutes the output inside
each block, because the slope is a nonzero element of the prime field. -/
lemma independent (hc : mass c ≠ 0) (u : Fin d → ZMod p)
    (s : PermN (p*d)) (h : Commute s (rho p d)) :
    Z c point (twist (tr u) s) = Z c point s := by
  let v (a : Fin d) := ∑ t,(c t:ZMod p) * u (block ((s^t.val) (slot 0 a)))
  let w (a : Fin d) := v a / mass c
  have eq : out c (twist (tr u) s) point ∘ tr u = out c s point ∘ tr w := by
    funext i
    obtain ⟨j,a,rfl⟩ := slots i
    rw [Function.comp_apply,Function.comp_apply,conjugate,tr_apply]
    have e : (∑ t,(c t:ZMod p) * u (block ((s^t.val) (slot j a)))) = v a := by
      exact sum_congr rfl fun t _ => by rw [stay h t.val j]
    rw [e,slope c h j,slope c h (j + w a),mul_add,
      show mass c * w a = v a from mul_div_cancel₀ _ hc,map_add,add_assoc]
  unfold Z
  rw [← D_tr u (out c (twist (tr u) s) point),eq,D_tr]

def survivors (A : Finset (Fin d → ZMod p)) : Finset (PermN (p*d)) :=
  (orbit (rho p d)).filter fun s => Commute s (rho p d) ∧ ∀ q ∈ A,Commute s (tr q)

lemma twist_comm {s : PermN (p*d)} (u : Fin d → ZMod p) {v : Fin d → ZMod p}
    (h : Commute s (tr v)) : Commute (twist (tr u) s) (tr v) :=
  ((tr_comm u v).mul_left h).mul_left (tr_comm u v).inv_left

/-- The family is finite and abelian. Imposing one more fixed condition
never breaks any previous one, so only simultaneous fixed points remain. -/
lemma reduce (hc : mass c ≠ 0) (A : Finset (Fin d → ZMod p)) :
    ∑ s ∈ orbit (rho p d),Z c point s = ∑ s ∈ survivors A,Z c point s := by
  induction A using Finset.induction_on with
  | empty =>
    have z := fixed_sum (Fact.out : p.Prime) (twist (rho p d))
      (twist_period (tr_period (fun _ : Fin d => (1:ZMod p)))) (Z c point)
      (orbit (rho p d)) (fun s _ => uniform c s) (fun _ => stable _)
    simpa only [survivors,fixed_iff,notMem_empty,IsEmpty.forall_iff,implies_true,
      forall_const,and_true] using z
  | @insert u A _ ih =>
    have closed (s) (hs : s ∈ survivors A) : twist (tr u) s ∈ survivors A := by
      obtain ⟨hs,h,hA⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨stable _ hs,twist_comm u h,fun v hv => twist_comm u (hA v hv)⟩
    rw [ih,fixed_sum (Fact.out : p.Prime) (twist (tr u))
      (twist_period (tr_period u)) (Z c point) (survivors A)
      (fun s hs => independent c hc u s (mem_filter.mp hs).2.1) closed]
    congr 1
    ext s
    simp only [survivors,mem_filter,fixed_iff,forall_mem_insert]
    tauto

lemma not_fixed {s : PermN (p*d)} (h : s ∈ orbit (rho p d)) (i : Fin (p*d)) : s i ≠ i := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp h
  obtain ⟨x,rfl⟩ := σ.surjective i
  obtain ⟨j,a,rfl⟩ := slots x
  simp [twist,rho,tr_apply,slot_eq]

lemma same_block {s : PermN (p*d)} (h : s ∈ survivors univ) (a : Fin d) :
    ∃ j : ZMod p,j ≠ 0 ∧ s (slot 0 a) = slot j a := by
  obtain ⟨j,b,e⟩ := slots (s (slot 0 a))
  by_cases hb : b = a
  · subst b
    exact ⟨j,by intro h0;subst j;exact not_fixed (mem_filter.mp h).1 _ e.symm,e.symm⟩
  let u (x : Fin d) : ZMod p := if x = a then 1 else 0
  have fixed := (mem_filter.mp h).2.2 u (mem_univ _)
  have eq := congrArg (fun v : PermN (p*d) => v (slot 0 a)) fixed.eq
  simp only [Perm.mul_apply,← e,tr_apply,u,hb,ite_false,ite_true,add_zero,zero_add] at eq
  have bad := s.injective (eq.trans e)
  simp [slot_eq] at bad

def translation (q : Fin d → (ZMod p)ˣ) : PermN (p*d) := tr (fun a => (q a:ZMod p))

lemma classify {s : PermN (p*d)} (h : s ∈ survivors univ) :
    ∃ q : Fin d → (ZMod p)ˣ,translation q = s := by
  choose j hn e using same_block h
  refine ⟨fun a => Units.mk0 (j a) (hn a),Equiv.ext ?_⟩
  intro i
  obtain ⟨k,a,rfl⟩ := slots i
  have eq := follow (mem_filter.mp h).2.1 1 k a
  rw [pow_one,e,tr_apply] at eq
  rw [translation,tr_apply,eq,add_comm k]
  rfl

lemma realize (q : Fin d → (ZMod p)ˣ) : translation q ∈ survivors univ := by
  refine mem_filter.mpr ⟨?_,tr_comm _ _,fun _ _ => tr_comm _ _⟩
  let f (a : Fin d) := Equiv.mulLeft₀ (q a:ZMod p) (q a).ne_zero
  refine mem_image.mpr ⟨rows f,mem_univ _,Equiv.ext ?_⟩
  intro i
  obtain ⟨i,rfl⟩ := (rows f).surjective i
  obtain ⟨j,a,rfl⟩ := slots i
  have h := twist_pow (rows f) (rho p d) 1 (slot j a)
  rw [pow_one,pow_one] at h
  rw [h]
  simp [rho,translation,rows_apply,tr_apply,f,mul_add]

lemma unique : Function.Injective (translation (p:=p) (d:=d)) := by
  intro q r e
  funext a
  have h := congrArg (fun s : PermN (p*d) => s (slot 0 a)) e
  apply Units.ext
  simpa only [translation,tr_apply,zero_add,slot_eq,and_true] using h

def scaled (i : Fin (p*d)) : Polynomial (ZMod p) := C (mass c) * point i

lemma survivor_value (hc : mass c ≠ 0) (q : Fin d → (ZMod p)ˣ) :
    Z c point (translation q) = D (scaled (d:=d) c) := by
  let u (a : Fin d) : ZMod p := ∑ t,(c t:ZMod p) * ((t.val:ZMod p) * (q a:ZMod p))
  let w (a : Fin d) := u a / mass c
  have eq : out c (translation q) point = scaled c ∘ tr w := by
    funext i
    obtain ⟨j,a,rfl⟩ := slots i
    rw [Function.comp_apply,scaled,point_tr,mul_add,← map_mul,
      show mass c * w a = u a from mul_div_cancel₀ _ hc]
    have t (k : ℕ) : point ((translation q ^ k) (slot j a)) =
        point (slot j a) + C ((k:ZMod p) * (q a:ZMod p)) := by
      rw [translation,tr_pow,point_apply,point_apply,map_add,add_assoc]
    simp only [out,t,mul_add,sum_add_distrib,← sum_mul,mass,u,map_sum,map_mul,
      map_intCast,map_natCast]
  rw [Z,eq,D_tr]

lemma count_survivors :
    (survivors (univ : Finset (Fin d → ZMod p))).card = (p-1)^d := by
  have eq : (survivors (univ : Finset (Fin d → ZMod p))) = univ.image translation := by
    ext s
    rw [mem_image]
    exact ⟨fun h => let ⟨q,hq⟩ := classify h; ⟨q,mem_univ _,hq⟩,
      fun ⟨q,_,e⟩ => e ▸ realize q⟩
  rw [eq,card_image_of_injective _ unique,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_units,ZMod.card]

theorem nonvanishing (hc : mass c ≠ 0) (d : ℕ) :
    test c (rho p d) point ≠ 0 := by
  have h : Function.Injective (scaled (d:=d) c) := by
    intro i j he
    have nz : (C (mass c) : Polynomial (ZMod p)) ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors
      C C_injective (mem_nonZeroDivisors_of_ne_zero hc)
    exact point_inj (mul_left_cancel₀ nz he)
  have eq : ∑ s ∈ survivors (univ : Finset (Fin d → ZMod p)),Z c point s =
      ∑ _s ∈ survivors (univ : Finset (Fin d → ZMod p)),D (scaled (d:=d) c) := by
    apply sum_congr rfl
    intro s hs
    obtain ⟨q,rfl⟩ := classify hs
    exact survivor_value c hc q
  rw [test,reduce c hc univ,eq,sum_const,count_survivors,nsmul_eq_mul,Nat.cast_pow]
  apply mul_ne_zero ((D_ne _).mpr point_inj)
  apply mul_ne_zero _ ((D_ne _).mpr h)
  apply pow_ne_zero
  rw [Ne,CharP.cast_eq_zero_iff _ p]
  have hp : p.Prime := Fact.out
  exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
    (Nat.sub_lt hp.pos one_pos)

lemma rich_grid (hc : mass c ≠ 0) (d : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ z : Fin (p*d) → K,test c (rho p d) z ≠ 0 := by
  let z (i : Fin (p*d)) : ℤ[X] :=
    let x := (index p d).symm i
    X^(x.2.val+1) + C (x.1.val:ℤ)
  apply lift_test c (p:=p) z
  have eq : mapRingHom (Int.castRingHom (ZMod p)) ∘ z = point := by
    funext i
    change Polynomial.map (Int.castRingHom (ZMod p)) (z i) = point i
    simp only [z,point,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_C]
    rw [map_natCast,ZMod.natCast_zmod_val]
  rw [eq]
  exact nonvanishing c hc d

open scoped Fin.CommRing in
lemma rotate (hp : 0 < p) (i : Fin p × Fin d) (t : Fin p) :
    (rho p d ^ t.val) (finProdFinEquiv i) =
    finProdFinEquiv ((⟨(i.1.val+t.val) % p,Nat.mod_lt _ hp⟩ : Fin p),i.2) := by
  have e (a : Fin p) : finProdFinEquiv (a,i.2) = slot (ZMod.finEquiv p a) i.2 := by
    simp [slot,index]
  have h : (⟨(i.1.val+t.val) % p,Nat.mod_lt _ hp⟩ : Fin p) = i.1 + (t.val:Fin p) := by
    rw [Fin.cast_val_eq_self]
    exact Fin.ext (Fin.val_add _ _).symm
  rw [h,show finProdFinEquiv i = slot (ZMod.finEquiv p i.1) i.2 from e i.1,
    e,rho_pow,map_add,map_natCast]

end Blocks

lemma embed_list {K : Type} (s : Finset K) (le : n ≤ s.card) :
    ∃ f : Fin n → K,Function.Injective f ∧ ∀ i,f i ∈ s := by
  let e := s.equivFin.symm.toEmbedding
  let f := (Fin.castLEEmb le).trans e
  exact ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective,fun i => (f i).property⟩


/-- Simultaneous injectivity for signed cyclic forms on any number of
prime cycles, with a different list at every coordinate and arbitrary
offsets. All comparisons, including those across cycles, are enforced. -/
theorem blocks {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (c : Fin p → ℤ) (hc : ¬ (p:ℤ) ∣ ∑ t,c t)
    {K : Type} [Field K] [CharZero K]
    (L : Fin p × Fin d → Finset K) (b : Fin p × Fin d → K)
    (hl : ∀ i,p*d ≤ (L i).card) :
    ∃ x : Fin p × Fin d → K,(∀ i,x i ∈ L i) ∧ Function.Injective x ∧
      Function.Injective (fun i => b i + ∑ t : Fin p,
        (c t:K) * x (⟨(i.1.val+t.val) % p,Nat.mod_lt _ hp.pos⟩,i.2)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p*d) := ⟨(mul_pos hp.pos hd).ne'⟩
  let e : Fin p × Fin d ≃ Fin (p*d) := finProdFinEquiv
  choose f hinj mem using fun i => embed_list _ (hl i)
  obtain ⟨v,hv⟩ := rich_grid c (mass_ne c hc) d K
  obtain ⟨z,hz,one,dis⟩ := lists c (rho p d) v hv
    (f ∘ e.symm) (fun i => hinj _) (b ∘ e.symm)
  refine ⟨z ∘ e,?_,one.comp e.injective,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := hz (e i)
    rw [Function.comp_apply,e.symm_apply_apply] at hj
    rw [Function.comp_apply,← hj]
    exact mem i j
  · have h := dis.comp e.injective
    simpa only [Function.comp_def,e,out,rotate hp.pos,Equiv.symm_apply_apply] using h

end
end PrimeBlocks

theorem Conjectures.AntimagicGraphs.PrimeCycleListSeparation : (by
  exact ∀ (p d : ℕ) (hp : Nat.Prime p), 0 < d →
    ∀ (c : Fin p → ℤ), (¬ (p : ℤ) ∣ ∑ t, c t) →
    ∀ (K : Type) [Field K] [CharZero K],
    let I := Fin p × Fin d
    ∀ (L : I → Finset K) (b : I → K),
      (∀ i, p * d ≤ (L i).card) →
      ∃ x : I → K, (∀ i, x i ∈ L i) ∧ Function.Injective x ∧
        Function.Injective (fun i : I => b i + ∑ t : Fin p,
          (c t : K) * x (⟨(i.1.val + t.val) % p, Nat.mod_lt _ hp.pos⟩, i.2))) := by
  intro p d hp hd c hc K _ _ I L b hl
  exact PrimeBlocks.blocks hp hd c hc L b hl
