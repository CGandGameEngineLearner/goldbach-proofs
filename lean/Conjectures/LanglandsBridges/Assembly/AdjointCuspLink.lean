import Conjectures.LanglandsBridges.V3OccurAdjointSatakeKernelReconstruction
import Conjectures.LanglandsBridges.V3OccurLeviTwistCuspCertificate

/-! Liu v3, Proposition 25.2 Step 6 → Proposition 4.7(3)(a).
A symmetric upstairs kernel does not generally induce a symmetric orbit matrix.
The off-diagonal multiplicities below include the true stabilizer factors. -/

open Conjectures.LanglandsBridges AdjointSatake
open scoped Classical
noncomputable section
namespace LiuCuspLink
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500

variable {G : Type} [Group G] {Γ K : Subgroup G}

abbrev FiniteMass (Γ K : Subgroup G) :=
  ∀ z : Orbit Γ K, Finite {a : Γ // z.out⁻¹ * a.val * z.out ∈ K}

theorem mass_pos (fin : FiniteMass Γ K) (x : Orbit Γ K) : 0 < mass Γ K x := by
  have := fin x
  have : Nonempty {a : Γ // x.out⁻¹ * a.val * x.out ∈ K} := ⟨⟨1, by simp⟩⟩
  exact Nat.card_pos

def point (x y : Orbit Γ K) : ℂ := if y = x then 1 else 0

theorem point_finite (x : Orbit Γ K) : (Function.support (point x)).Finite := by
  exact (Set.finite_singleton x).subset fun y hy => by
    by_contra h
    exact hy (by simp [point,show y ≠ x from h])

theorem pair_point (f : Orbit Γ K → ℂ) (x : Orbit Γ K) :
    pair Γ K f (point x) = f x / (mass Γ K x : ℂ) := by
  have h : Function.support (fun y => point x y * f y / (mass Γ K y : ℂ)) ⊆
      (↑({x} : Finset (Orbit Γ K)) : Set (Orbit Γ K)) := by
    intro y hy
    by_contra e
    exact hy (by simp [point,show y ≠ x from by simpa using e])
  rw [pair, finsum_eq_sum_of_support_subset _ h, Finset.sum_singleton]
  simp [point]

theorem pair_swap (f g : Orbit Γ K → ℂ) : pair Γ K f g = pair Γ K g f := by
  unfold pair
  exact finsum_congr fun z => by rw [mul_comm]

/-- The pushforward of an upstairs row must sum over **all** cosets over the target orbit. -/
def pushed (Γ K : Subgroup G) (J : Left K → Left K → ℂ) (x y : Orbit Γ K) : ℂ :=
  op Γ K J (point y) x

theorem push_row (J : Left K → Left K → ℂ) (fin : ∀ y, (Function.support (J y)).Finite)
    (x : Orbit Γ K) :
    (Function.support (pushed Γ K J x)).Finite ∧
    ∀ f : Orbit Γ K → ℂ, (∑ᶠ y, pushed Γ K J x y * f y) = op Γ K J f x := by
  let s := (fin (pick Γ K x)).toFinset
  let t := s.image (cl Γ K)
  have formula (f : Orbit Γ K → ℂ) : op Γ K J f x =
      ∑ u ∈ s, J (pick Γ K x) u * f (cl Γ K u) := by
    unfold op
    apply finsum_eq_sum_of_support_subset
    intro u hu
    exact (fin _).mem_toFinset.mpr (fun h => hu (by simp only [h,zero_mul]))
  have supp : Function.support (pushed Γ K J x) ⊆ (↑t : Set (Orbit Γ K)) := by
    intro y hy
    by_contra h
    apply hy
    rw [pushed,formula]
    apply Finset.sum_eq_zero
    intro u hu
    have ne : cl Γ K u ≠ y := fun he => h (Finset.mem_image.mpr ⟨u,hu,he⟩)
    simp [point, ne]
  refine ⟨t.finite_toSet.subset supp, ?_⟩
  intro f
  have bound : Function.support (fun y => pushed Γ K J x y * f y) ⊆ (↑t : Set (Orbit Γ K)) :=
    fun _ h => supp (fun e => h (by simp only [e,zero_mul]))
  rw [finsum_eq_sum_of_support_subset _ bound, formula]
  simp only [pushed,formula,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_eq_single_of_mem (cl Γ K u) (Finset.mem_image_of_mem _ hu)]
  · simp [point]
  · intro y _ h
    simp [point,Ne.symm h]

theorem push_balance (fin : FiniteMass Γ K) (J : Left K → Left K → ℂ)
    (adj : ∀ f b, (Function.support b).Finite → pair Γ K f (op Γ K J b) = pair Γ K (op Γ K J f) b)
    (x y : Orbit Γ K) :
    (mass Γ K y : ℂ) * pushed Γ K J x y = (mass Γ K x : ℂ) * pushed Γ K J y x := by
  have e := adj (point x) (point y) (point_finite y)
  rw [pair_swap (point x),pair_point,pair_point] at e
  have hx : (mass Γ K x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mass_pos fin x).ne'
  have hy : (mass Γ K y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mass_pos fin y).ne'
  rw [div_eq_div_iff hx hy] at e
  simpa only [pushed,mul_comm] using e

/-- Input is one local Satake chart; its rank, indexing and subgroup can vary with the place. -/
structure Chart (K : Subgroup G) (d : ℕ) where
  W : Type
  [grp : Group W]
  [finite : Fintype W]
  D : Type
  B : Subgroup G
  s : ℕ
  σ : W →* MulAut (Lat s)
  ht : Lat s → ℕ
  lead : D → Lat s
  a : D → G
  rev : D → D
  n : D → ℕ
  p : ∀ t, Fin (n t) → B
  heightMap : B →* Lat s
  δ : B →* ℂˣ
  M : Matrix (Fin d) (Fin d) (RingL s)
  invol : Function.Involutive rev
  inverse : ∀ t, DoubleCoset.doubleCoset (a (rev t)) K K = DoubleCoset.doubleCoset (a t)⁻¹ K K
  reps : ∀ t, (∀ g, g ∈ DoubleCoset.doubleCoset (a t) K K ↔ ∃ j, (p t j).val⁻¹ * g ∈ K) ∧
      ∀ j k, (p t j).val⁻¹ * (p t k).val ∈ K → j = k
  norm : ∀ u ∈ K.subgroupOf B, δ u = 1 ∧ heightMap u = 1
  orbitMass : let count := fun b : B => Set.range (fun u : K.subgroupOf B => (↑(u.val * b) : B ⧸ K.subgroupOf B))
    ∀ b : B, (count b).Finite ∧ (Nat.card (count b) : ℂ) * (δ b).val ^ 2 = (Nat.card (count b⁻¹) : ℂ)
  height : ∀ w m, ht (σ w m) = ht m
  triangular : let P := fun t => ∑ j, MonoidAlgebra.single (heightMap (p t j)) (δ (p t j) : ℂ)
    (∀ t w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P t) = P t) ∧
    (∀ m, ∃ t, (P t).coeff m ≠ 0 ∧ ∀ x, (P t).coeff x ≠ 0 → ht x < ht m ∨ ∃ w, x = σ w m) ∧
    (∀ t, (P t).coeff (lead t) ≠ 0) ∧
    (∀ t u, ht (lead u) ≤ ht (lead t) → u ≠ t → (P u).coeff (lead t) = 0)
  symmetry : let mat := fun t => M.map (evalL t)
    let similar := fun A B : Matrix (Fin d) (Fin d) ℂ =>
      ∃ T : (Matrix (Fin d) (Fin d) ℂ)ˣ, B = T.val * A * (T⁻¹).val
    (∀ t w, similar (mat t) (mat (t.comp (σ w).toMonoidHom))) ∧ (∀ t, similar (mat t) (mat t⁻¹))

attribute [local instance] Chart.grp Chart.finite
variable {d : ℕ}

def Chart.sat (C : Chart K d) (h : C.D →₀ ℂ) :=
  ∑ t ∈ h.support, h t • ∑ j, MonoidAlgebra.single (C.heightMap (C.p t j)) (C.δ (C.p t j) : ℂ)

theorem Chart.kernel (C : Chart K d) (fin : FiniteMass Γ K) (j : ℕ) :
    ∃ h : C.D →₀ ℂ, C.sat h = C.M.charpoly.coeff j ∧
      (∀ x, (Function.support (pushed Γ K (ker K C.a h) x)).Finite) ∧
      (∀ x y, (mass Γ K y : ℂ) * pushed Γ K (ker K C.a h) x y =
        (mass Γ K x : ℂ) * pushed Γ K (ker K C.a h) y x) ∧
      (∀ f x, (∑ᶠ y, pushed Γ K (ker K C.a h) x y * f y) = op Γ K (ker K C.a h) f x) ∧
      (∀ b, (Function.support b).Finite → (Function.support (op Γ K (ker K C.a h) b)).Finite) := by
  obtain ⟨hi,hs,hl,ht⟩ := C.triangular
  obtain ⟨hw,hinv⟩ := C.symmetry
  obtain ⟨h,⟨sat,_,_,row,_,_,_,compact,adj,_⟩,_⟩ :=
    (V3OccurAdjointSatakeKernelReconstruction G C.W C.D Γ K C.B C.s C.σ C.ht C.lead C.a C.rev
      C.n C.p C.heightMap C.δ fin C.invol C.inverse C.reps C.norm C.orbitMass C.height hi hs hl ht
      d C.M hw hinv).2 j
  exact ⟨h,sat,fun x => (push_row _ row x).1, push_balance fin _ adj,
    (fun f x => (push_row _ row x).2 f),compact⟩

#print axioms Chart.kernel

/-- Convert the exact form of (25.22) to the weak hypothesis for exponent 1.
The trace function itself need not have finite support. -/
theorem weak_one (T : (Orbit Γ K → ℂ) → Orbit Γ K → ℂ) (f : Orbit Γ K → ℂ) (c : ℂ)
    (compact : ∀ b, (Function.support b).Finite → (Function.support (T b)).Finite)
    (dual : ∀ b, (Function.support b).Finite → pair Γ K f (T b) = c * pair Γ K f b) :
    0 < (1 : ℕ) ∧ ∀ b : Orbit Γ K → ℂ, (Function.support b).Finite →
      pair Γ K f (((fun h => T h - c • h)^[1]) b) = 0 := by
  refine ⟨Nat.zero_lt_one, ?_⟩
  intro b hb
  let u := T b
  have hu : (Function.support u).Finite := compact b hb
  let s := (hu.union hb).toFinset
  have subu : Function.support u ⊆ (↑s : Set (Orbit Γ K)) :=
    fun _ hz => (hu.union hb).mem_toFinset.mpr (Or.inl hz)
  have subb : Function.support b ⊆ (↑s : Set (Orbit Γ K)) :=
    fun _ hz => (hu.union hb).mem_toFinset.mpr (Or.inr hz)
  have sub : Function.support (u - c • b) ⊆ (↑s : Set (Orbit Γ K)) := by
    intro z hz
    by_contra h
    have h₁ : u z = 0 := by by_contra hn; exact h (subu hn)
    have h₂ : b z = 0 := by by_contra hn; exact h (subb hn)
    exact hz (by simp [h₁,h₂])
  have eq (v : Orbit Γ K → ℂ) (hv : Function.support v ⊆ (↑s : Set (Orbit Γ K))) :
      pair Γ K f v = ∑ z ∈ s, v z * f z / (mass Γ K z : ℂ) := by
    unfold pair
    apply finsum_eq_sum_of_support_subset
    exact fun _ h => hv (fun hz => h (by simp [hz]))
  change pair Γ K f (u - c • b) = 0
  have key : pair Γ K f u = c * pair Γ K f b := dual b hb
  rw [eq _ subu, eq _ subb, Finset.mul_sum] at key
  rw [eq _ sub, ← sub_eq_zero.mpr key, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Simultaneous, parameter-independent reconstruction at every input place.
Only after the same family has been chosen do we quantify over the spectral data,
the trace function (without a support hypothesis), and the proper parabolics. -/
theorem adjointCusp {Y : Type} (C : Y → Chart K d) (fin : FiniteMass Γ K) :
    ∃ test : ∀ y, ℕ → ((C y).D →₀ ℂ),
      (∀ y j, (C y).sat (test y j) = (C y).M.charpoly.coeff j) ∧
      (∀ y j b, (Function.support b).Finite →
        (Function.support (op Γ K (ker K (C y).a (test y j)) b)).Finite) ∧
      (let T := fun y j => op Γ K (ker K (C y).a (test y j))
       ∀ (k Δ P Z : Type) [NontriviallyNormedField k] [IsAlgClosed k] [CharZero k]
         [Group Δ] [TopologicalSpace Δ] [PartialOrder P] [WellFoundedLT P]
         (ι : k ≃+* ℂ) (U : Δ →* Matrix (Fin d) (Fin d) k)
         (F : Y → Δ) (deg : Y → ℕ) (f : Orbit Γ K → ℂ) (N : Y → ℕ → ℕ)
         (len : P → Z → ℕ) (arg : ∀ p z, Fin (len p z) → Orbit Γ K)
         (wt : ∀ p z, Fin (len p z) → ℂ)
         (R : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)]
         [∀ p, Algebra.FiniteType ℂ (R p)] (a : ∀ p, Y → ℕ → R p)
         (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (Z → ℂ)),
       let coeff := fun y j => ι ((U (F y)).charpoly.coeff j)
       let diff := fun y j h => T y j h - coeff y j • h
       let gap := fun p y j => a p y j - algebraMap ℂ (R p) (coeff y j)
       let ct := fun p (h : Orbit Γ K → ℂ) z => ∑ i, wt p z i * h (arg p z i)
       let lower := fun p h => ∀ q, q < p → ct q h = 0
       Continuous U →
       (∀ W : Submodule k (Fin d → k), (∀ g x, x ∈ W → (U g).mulVec x ∈ W) →
         ∃ W' : Submodule k (Fin d → k), (∀ g x, x ∈ W' → (U g).mulVec x ∈ W') ∧ IsCompl W W') →
       (∀ x, (∀ g, (U g).mulVec x = x) → x = 0) →
       (∀ y, 0 < deg y) →
       (∀ y t, (U (F y)).charpoly.IsRoot t → ‖t‖ = 1) →
       (∀ z : kˣ, ‖(z : k)‖ = 1 → ∃ ψ : Δ →* kˣ,
         Continuous (fun g => (ψ g : k)) ∧ ∀ y, ψ (F y) = z ^ deg y) →
       (∀ y j, j ≤ d → 0 < N y j ∧ ∀ b : Orbit Γ K → ℂ, (Function.support b).Finite →
         pair Γ K f (((diff y j)^[N y j]) b) = 0) →
       (∀ p z, ∑ i, wt p z i = 1) →
       (∀ p y j h, j ≤ d → lower p h →
         lower p (T y j h) ∧ ct p (T y j h) = act p (a p y j) (ct p h)) →
       (∀ p (χ : R p →ₐ[ℂ] ℂ), ∃ (A : Δ →* Matrix (Fin d) (Fin d) k) (u : Fin d → kˣ)
         (S : Set Y) (y₀ : Y) (v : Fin d → k),
         Continuous A ∧ Dense {g : Δ | ∃ y ∈ S, ∃ h : Δ, g = h * F y * h⁻¹} ∧ y₀ ∈ S ∧
         (A (F y₀)).IsUpperTriangular ∧ (∀ i, ‖A (F y₀) i i‖ = 1) ∧
         (∀ g i j, A g i j ≠ 0 → u i = u j) ∧
         v ≠ 0 ∧ (∀ g, (A g).mulVec v = v) ∧ (∀ i, v i ≠ 0 → u i = 1) ∧
         ∀ y ∈ S, ∀ j, j ≤ d → χ (a p y j) =
           ι (((Matrix.diagonal fun i => (u i : k) ^ deg y) * A (F y)).charpoly.coeff j)) →
       (∀ y j, j ≤ d → ((diff y j)^[N y j]) f = 0) ∧
       (∀ p, ∃ (B : Finset (Y × Fin (d+1))) (b : Y × Fin (d+1) → R p),
         ∑ i ∈ B, b i * gap p i.1 i.2.val ^ N i.1 i.2.val = 1) ∧
       ∀ p, ct p f = 0) := by
  choose test hs hf hsym he compact using fun y j => (C y).kernel fin j
  refine ⟨test, hs, compact, ?_⟩
  intro T k Δ P Z _ _ _ _ _ _ _ ι U F deg f N len arg wt R _ _ _ a act
    coeff diff gap ct lower hU ss trivialFixed hdeg hunit hext hweak hwt transfer boundary
  let H := fun y j => pushed Γ K (ker K (C y).a (test y j))
  have eq : (fun y j (b : Orbit Γ K → ℂ) x => ∑ᶠ z, H y j x z * b z) = T := by
    funext y j b x
    exact he y j b x
  have goal := V3OccurLeviTwistCuspCertificate k Δ Y (Orbit Γ K) P Z ι d U F deg
    (mass Γ K) H f N len arg wt R a act hU ss trivialFixed hdeg hunit hext
    (mass_pos fin) hf hsym
  rw [eq] at goal
  exact goal hweak hwt transfer boundary

#print axioms V3OccurAdjointSatakeKernelReconstruction
#print axioms V3OccurLeviTwistCuspCertificate
#print axioms push_balance
#print axioms weak_one
#print axioms adjointCusp
end LiuCuspLink
