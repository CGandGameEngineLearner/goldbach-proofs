import Conjectures.LanglandsBridges.Assembly.Core.FromExcursions
open LiuPairCount
noncomputable section
namespace LiuMass
variable {G : Type} [Group G] (Γ K : Subgroup G)
open scoped Classical

abbrev Test := Q Γ K →₀ ℂ
def mass (g : G) : Test Γ K :=
  Finsupp.single (cls Γ K g) (wt Γ K (cls Γ K g) : ℂ)

def tracePair (f : Q Γ K → ℂ) : Module.Dual ℂ (Test Γ K) :=
  Finsupp.linearCombination ℂ (fun x => f x / (wt Γ K x : ℂ))

lemma cl (γ : G) (hγ : γ ∈ Γ) (g : G) :
    cls Γ K (γ*g) = cls Γ K g := by
  symm
  rw [cls, cls, DoubleCoset.eq]
  exact ⟨γ,hγ,1,K.one_mem,by simp⟩

lemma cr (k : G) (hk : k ∈ K) (g : G) :
    cls Γ K (g*k) = cls Γ K g := by
  symm
  rw [cls, cls, DoubleCoset.eq]
  exact ⟨1,Γ.one_mem,k,hk,by simp⟩

lemma ml (γ : G) (hγ : γ ∈ Γ) (g : G) :
    mass Γ K (γ*g) = mass Γ K g := by simp only [mass,cl Γ K γ hγ]

lemma mr (k : G) (hk : k ∈ K) (g : G) :
    mass Γ K (g*k) = mass Γ K g := by simp only [mass,cr Γ K k hk]

lemma scaled (x : Q Γ K) :
    mass Γ K x.out = Finsupp.single x (wt Γ K x : ℂ) := by
  unfold mass
  rw [show cls Γ K x.out = x from DoubleCoset.out_eq' x]

section Discrete
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [DiscreteTopology Γ]
  (hc : IsCompact (K : Set G))
include hc

lemma pair_mass (f : Q Γ K → ℂ) (x : Q Γ K) :
    tracePair Γ K f (mass Γ K x.out) = f x := by
  rw [scaled,tracePair,Finsupp.linearCombination_single,smul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (wt_pos Γ K hc x).ne')

lemma pair_ne (f : Q Γ K → ℂ) (h : f ≠ 0) : tracePair Γ K f ≠ 0 := by
  intro hz
  apply h
  funext x
  rw [← pair_mass Γ K hc f x, hz]
  rfl

lemma generate : Submodule.span ℂ (Set.range (mass Γ K)) = ⊤ := by
  apply top_unique
  intro h hh
  clear hh
  induction h using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | single x c =>
    have hx : mass Γ K x.out ∈ Submodule.span ℂ (Set.range (mass Γ K)) :=
      Submodule.subset_span ⟨x.out,rfl⟩
    have h' := Submodule.smul_mem _ (c / (wt Γ K x : ℂ)) hx
    rw [scaled, Finsupp.smul_single,smul_eq_mul,div_mul_cancel₀ _
      (Nat.cast_ne_zero.mpr (wt_pos Γ K hc x).ne')] at h'
    exact h'
end Discrete

lemma rep_sum {a : G} {n : ℕ} (b : Fin n → G) (hb : Reps K a b) (g : G) :
    ∑ i, mass Γ K (g * b i) = ∑ i, mass Γ K ((cls Γ K g).out * b i) := by
  obtain ⟨γ,hγ,k,hk,hg⟩ := DoubleCoset.mk_out_eq_mul Γ K g
  rw [hg]
  simp only [mul_assoc, ml Γ K γ hγ]
  symm
  exact LiuAssembly.sum_unique K (fun z => mass Γ K (g*z))
    (fun z u hu => by rw [← mul_assoc,mr Γ K u hu])
    (LiuSynthesis.reps_left K a k hk hb) hb
lemma count {n : ℕ} (b : Fin n → G) (x y : Q Γ K) (c : ℂ) :
    (∑ i, (Finsupp.single y c : Test Γ K) (cls Γ K (x.out * b i))) =
    (Nat.card (Hit Γ K b x.out y.out) : ℂ) * c := by
  have hy : cls Γ K y.out = y := DoubleCoset.out_eq' y
  simp only [Finsupp.single_apply, Hit, hy, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [eq_comm (a := y)]
  rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]

lemma count_mass {n : ℕ} (b : Fin n → G) (x y : Q Γ K) :
    (∑ i, mass Γ K (x.out * b i)) y =
    (Nat.card (Hit Γ K b x.out y.out) : ℂ) * (wt Γ K y : ℂ) := by
  rw [← count]
  change (Finsupp.lapply y : Test Γ K →ₗ[ℂ] ℂ) (∑ i, mass Γ K (x.out * b i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.lapply_apply,mass,Finsupp.single_apply]
  by_cases e : cls Γ K (x.out * b i) = y
  · rw [e]
  · simp [e,Ne.symm e]

/-- Unnormalized right convolution by a double coset sends the weighted
mass at g to the sum of masses for the INVERSE double coset. -/
lemma adjoint {a : G} {n m : ℕ} (p : Fin n → G) (q : Fin m → G)
    (hp : Reps K a p) (hq : Reps K a⁻¹ q) (g : G) (x : Q Γ K) :
    ∑ i, mass Γ K g (cls Γ K (x.out * p i)) =
    (∑ i, mass Γ K (g * q i)) x := by
  rw [rep_sum Γ K q hq, count_mass]
  let y := cls Γ K g
  change (∑ i, Finsupp.single y (wt Γ K y : ℂ) (cls Γ K (x.out * p i))) = _
  rw [count]
  exact_mod_cast balance Γ K hp hq x.out y.out

end LiuMass
#print axioms LiuMass.adjoint
#print axioms LiuMass.generate
#print axioms LiuMass.pair_ne
