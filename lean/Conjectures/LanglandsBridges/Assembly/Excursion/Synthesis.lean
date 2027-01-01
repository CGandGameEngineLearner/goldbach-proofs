import Conjectures.LanglandsBridges.Assembly.Excursion.Hecke

namespace LiuRepair.Cosets
noncomputable section
open scoped Classical
open LiuPairCount

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {Γ K : Subgroup G} [DiscreteTopology Γ]
  {k : Type} [Field k] [CharZero k]

structure Test (G k : Type) where
  terms : Finset G
  coeff : G → k

variable (ho : IsOpen (K : Set G)) (hk : IsCompact (K : Set G))

def forward (t : Test G k) : Module.End k (tests k (Q Γ K)) :=
  ∑ a ∈ t.terms, t.coeff a • restrictAct (wt_pos Γ K hk) (pieces K ho hk a) (pieces K ho hk a⁻¹)

def reverse (t : Test G k) : Module.End k (Q Γ K → k) :=
  ∑ a ∈ t.terms, t.coeff a • act (pieces K ho hk a⁻¹)

theorem transpose_test (t : Test G k) (L : Module.Dual k (tests k (Q Γ K))) (x : Q Γ K) :
    L (forward ho hk t (pt k x)) = reverse ho hk t (density L) x / (wt Γ K x : k) := by
  unfold forward reverse
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [LinearMap.smul_apply,map_smul,transpose_point,LinearMap.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_div_assoc]

/-- Finite sampling in each constant-term orbit. Positive length is essential. -/
structure ConstantRows (Γ K : Subgroup G) (P : Type) where
  N : P → Subgroup G
  n : P × Q Γ K → ℕ
  b : ∀ j, Fin (n j) → N j.1
  positive : ∀ j, 0 < n j

variable {P : Type} (R : ConstantRows Γ K P)

def loc (j : P × Q Γ K) (i : Fin (R.n j)) : Q Γ K :=
  cls Γ K ((R.b j i).val * j.2.out)

abbrev cuspAt (k : Type) [Field k] := cusp k (Q Γ K) (P × Q Γ K) R.n (loc R)

/-- Fixed-level reduction bound on the actual double quotient. -/
def Reduces : Prop :=
  ∃ S : Finset (Q Γ K), ∀ x ∉ S, ∃ p : P, ∀ u : R.N p, cls Γ K (u.val * x.out) = x

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [DiscreteTopology ↥Γ] in
theorem vanish (f : Q Γ K → k) (hf : f ∈ cuspAt R k) (x : Q Γ K)
    (p : P) (hp : ∀ u : R.N p, cls Γ K (u.val * x.out) = x) : f x = 0 := by
  have h : ∑ i, f (loc R (p,x) i) = 0 := hf (p,x)
  have he : ∀ i, loc R (p,x) i = x := fun i => hp (R.b (p,x) i)
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (R.positive _).ne')

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [DiscreteTopology ↥Γ] in
theorem inc (hr : Reduces R) : cuspAt R k ≤ tests k (Q Γ K) := by
  obtain ⟨S,hS⟩ := hr
  intro f hf
  apply S.finite_toSet.subset
  intro x hx
  by_contra h
  obtain ⟨p,hp⟩ := hS x h
  exact hx (vanish R f hf x p hp)

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [DiscreteTopology ↥Γ] in
theorem finite_dim (hr : Reduces R) : FiniteDimensional k (cuspAt R k) := by
  obtain ⟨S,hS⟩ := hr
  let ev : cuspAt R k →ₗ[k] (S → k) :=
    { toFun := fun f x => f.val x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective ev
  intro f g he
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ S
  · exact congrFun he ⟨x,hx⟩
  · obtain ⟨p,hp⟩ := hS x hx
    exact (vanish R _ f.property x p hp).trans (vanish R _ g.property x p hp).symm

#print axioms transpose_test
#print axioms finite_dim

/-- Conditional synthesis at a fixed compact open level. The functional is not
assumed nonzero on the cusp space. Its representing density is unrestricted. -/
theorem at_level [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    {W PiG I D : Type} [Group W] [TopologicalSpace PiG]
    (e : k ≃+* ℂ) (ι : W → PiG) (r : I → ℕ)
    (hr : Reduces R)
    (L : Module.Dual k (tests k (Q Γ K))) (hn : L ≠ 0)
    (t : D → Test G k) (lam : D → k)
    (he : ∀ j h, L (forward ho hk (t j) h) = lam j * L h)
    (criterion : ∀ b : Q Γ K → k, (∀ j, reverse ho hk (t j) b = lam j • b) → b ∈ cuspAt R k)
    (p : ∀ i, ExcursionPacket k (Fin (r i) → W) (tests k (Q Γ K)) L)
    (A : ∀ i, (Fin (r i) → PiG) → Module.End k (cuspAt R k))
    (c : ∀ i, (Fin (r i) → PiG) → k)
    (hdense : DenseRange ι)
    (hcomm : ∀ i j g h, Function.Commute (A i g) (A j h))
    (hA : ∀ i v x, Continuous (fun g => (A i g v).val x))
    (hc : ∀ i, Continuous (c i))
    (restrictOp : ∀ i w v, Submodule.inclusion (inc R hr) (A i (ι ∘ w) v) =
      (p i).op w (Submodule.inclusion (inc R hr) v))
    (restrictValue : ∀ i w, c i (ι ∘ w) = (p i).value w) :
    density L ≠ 0 ∧ density L ∈ cuspAt R k ∧ (Function.support (density L)).Finite ∧
    (∀ j, reverse ho hk (t j) (density L) = lam j • density L) ∧
    (∃ v, L (Submodule.inclusion (inc R hr) v) ≠ 0) ∧
    (∀ i g v, L (Submodule.inclusion (inc R hr) (A i g v)) = c i g * L (Submodule.inclusion (inc R hr) v)) ∧
    ∃ v : cuspAt R k, v ≠ 0 ∧ ∀ i g, A i g v = c i g • v := by
  have : FiniteDimensional k (cuspAt R k) := finite_dim R hr
  have hw := wt_pos Γ K hk
  have hf := density_ne hw hn
  have hd : ∀ x, L (pt k x) = density L x / (wt Γ K x : k) := by
    intro x
    rw [density, mul_div_cancel_left₀ _ (mass_ne hw x)]
  have ht := fun j => transpose_test ho hk (t j) L
  have eqs := hecke_of_point_transpose (density L) (wt Γ K) L (pt k)
    (fun j => forward ho hk (t j)) (fun j => reverse ho hk (t j)) lam
    (mass_ne hw) hd ht he
  have res := cusp_of_excursion_transport e ι r (tests k (Q Γ K)) L (density L)
    (wt Γ K) (pt k) (fun j => forward ho hk (t j)) (fun j => reverse ho hk (t j)) lam
    hw hf hd ht he criterion (inc R hr) (fun _ h => h)
    (by intro x; simp [pt]) (by intro x y h; simp [pt,h])
    p A c hdense hcomm hA hc restrictOp restrictValue
  exact ⟨hf,res.1,inc R hr res.1,eqs,res.2⟩

#print axioms at_level
end
end LiuRepair.Cosets
