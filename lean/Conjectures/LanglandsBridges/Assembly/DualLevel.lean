import Conjectures.LanglandsBridges.Assembly.AtLevel
import Conjectures.LanglandsBridges.Assembly.Core.Local

open Conjectures.LanglandsBridges LiuAssembly

namespace LiuSynthesis

/-- Left multiplication by a subgroup element permutes the represented cosets. -/
lemma reps_left {H : Type} [Group H] (K : Subgroup H) (h k : H) (hk : k ∈ K)
    {n : ℕ} {p : Fin n → H} (hp : Reps K h n p) :
    Reps K h n (fun i => k * p i) := by
  have shift (u : H) (hu : u ∈ K) (z : H)
      (hz : z ∈ DoubleCoset.doubleCoset h K K) :
      u*z ∈ DoubleCoset.doubleCoset h K K := by
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
    exact DoubleCoset.mem_doubleCoset.mpr ⟨u*a, K.mul_mem hu ha, b, hb, by group⟩
  constructor
  · intro z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := (hp.1 _).mp (shift k⁻¹ (K.inv_mem hk) z hz)
      exact ⟨i, by simpa [mul_assoc] using hi⟩
    · rintro ⟨i, hi⟩
      have hs := (hp.1 (k⁻¹*z)).mpr ⟨i, by simpa [mul_assoc] using hi⟩
      simpa using shift k hk _ hs
  · intro i j hij
    exact hp.2 _ _ (by simpa [mul_assoc] using hij)

section
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [DecidableEq I] {V : Type} [AddCommGroup V] [Module ℂ V]
  (τ : Representation ℂ (Adeles G K) V)

/-- Coordinates with distinct indices commute without a commutativity assumption on the groups. -/
lemma coor_comm {i j : I} (h : i ≠ j) (a : G i) (b : G j) (x : V) :
    τ (RestrictedProduct.mulSingle K i a) (τ (RestrictedProduct.mulSingle K j b) x) =
    τ (RestrictedProduct.mulSingle K j b) (τ (RestrictedProduct.mulSingle K i a) x) := by
  have hmul : RestrictedProduct.mulSingle K i a * RestrictedProduct.mulSingle K j b =
      RestrictedProduct.mulSingle K j b * RestrictedProduct.mulSingle K i a := by
    ext k
    by_cases hk : k = i
    · subst k; simp [h]
    · simp [hk]
  simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun g => τ g x) hmul

/-- The unweighted Hecke operator indexed by a complete set of right cosets. -/
noncomputable def heckeSum (v : I) {n : ℕ} (p : Fin n → G v) : Module.End ℂ V :=
  ∑ j, τ (RestrictedProduct.mulSingle K v (p j))

def LevelFixed (L : ∀ i, Subgroup (G i)) (x : V) : Prop :=
  ∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x

lemma heckeSum_apply (v : I) {n : ℕ} (p : Fin n → G v) (x : V) :
    heckeSum G K τ v p x = ∑ j, τ (RestrictedProduct.mulSingle K v (p j)) x := by
  simp [heckeSum, LinearMap.sum_apply]

lemma heckeSum_comm {v w : I} (h : v ≠ w) {m n : ℕ} (p : Fin m → G v) (q : Fin n → G w) :
    Function.Commute (heckeSum G K τ v p) (heckeSum G K τ w q) := by
  intro x
  simp only [heckeSum_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    coor_comm G K τ h (p i) (q j) x

lemma heckeSum_fixed (v : I) (h : G v) {n : ℕ} (p : Fin n → G v)
    (hp : Reps (K v) h n p) (L : ∀ i, Subgroup (G i)) (hv : L v = K v)
    (x : V) (hx : LevelFixed G K τ L x) :
    LevelFixed G K τ L (heckeSum G K τ v p x) := by
  intro i k hk
  rw [heckeSum_apply, map_sum]
  by_cases hi : i = v
  · subst i
    rw [hv] at hk
    let ι := RestrictedProduct.mulSingleMonoidHom K v
    have aux (z k' : G v) (hk' : k' ∈ K v) : τ (ι (z * k')) x = τ (ι z) x := by
      have eq : τ (ι k') x = x := hx v k' (by rwa [hv])
      rw [map_mul ι, map_mul, mul_apply_eq_comp, eq]
    calc
      _ = ∑ j, τ (ι (k * p j)) x := by
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_mul ι, map_mul, mul_apply_eq_comp]; rfl
      _ = _ := sum_unique (K v) (fun z => τ (ι z) x) aux (reps_left (K v) h k hk hp) hp
  · exact Finset.sum_congr rfl fun j _ => by
      rw [coor_comm G K τ hi, hx i k hk]

end


variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]

/-- A nonzero joint eigenfunctional on a single level supplies a joint
eigenvector for all spherical operators. Only commutation at the same
place, on that level, is a hypothesis. -/
theorem eigenvectorAtLevel
    (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ (Adeles G K) A)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ) (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (L : ∀ i, Subgroup (G i)) (hgood : ∀ i ∈ U, L i = K i)
    (hbad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (J : U → Type) (a : ∀ v, J v → G v.val) (n : ∀ v, J v → ℕ)
    (b : ∀ v j, Fin (n v j) → G v.val)
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (hcomm : ∀ v j k x, LevelFixed G K τ L x →
      heckeSum G K τ v.val (b v j) (heckeSum G K τ v.val (b v k) x) =
      heckeSum G K τ v.val (b v k) (heckeSum G K τ v.val (b v j) x))
    (c : ∀ v, J v → ℂ) (φ : V →ₗ[ℂ] ℂ)
    (hφ : ∃ x, LevelFixed G K τ L x ∧ φ x ≠ 0)
    (heigen : ∀ v j x, LevelFixed G K τ L x →
      φ (heckeSum G K τ v.val (b v j) x) = c v j * φ x) :
    ∃ x : V, x ≠ 0 ∧ LevelFixed G K τ L x ∧ (∀ g ∈ level G K U, τ g x = x) ∧
      ∀ v j, ∑ i, τ (RestrictedProduct.mulSingle K v.val (b v j i)) x = c v j • x := by
  obtain ⟨E, hE, he, hk⟩ := existsFixedSpace G K U ρ τ hτ hK hU L hgood hbad
  let T : (Σ v, J v) → Module.End ℂ E := fun t =>
    (heckeSum G K τ t.1.val (b t.1 t.2)).restrict
      (fun x hx => (he _).mpr (heckeSum_fixed G K τ t.1.val _ _ (hb t.1 t.2)
        L (hgood _ t.1.property) x ((he x).mp hx)))
  have hT : ∀ i j, Function.Commute (T i) (T j) := by
    rintro ⟨v,j⟩ ⟨w,k⟩ x
    apply Subtype.ext
    by_cases hv : v = w
    · subst w
      exact hcomm v j k x.val ((he x.val).mp x.property)
    · exact heckeSum_comm G K τ (fun h => hv (Subtype.ext h)) (b v j) (b w k) x.val
  have hne : φ.comp E.subtype ≠ 0 := by
    obtain ⟨x,hx,h⟩ := hφ
    intro heq
    exact h (DFunLike.congr_fun heq ⟨x, (he x).mpr hx⟩)
  obtain ⟨x,hx,hxT⟩ := (PrescribedJointEigenvector ℂ E (Σ v, J v) T
    (fun t => c t.1 t.2) (φ.comp E.subtype) hT hne
    (fun t y => heigen t.1 t.2 y.val ((he y.val).mp y.property))).1
  refine ⟨x.val, fun h => hx (Subtype.ext h), (he _).mp x.property, hk _ x.property, ?_⟩
  intro v j
  rw [← heckeSum_apply G K τ]
  exact congrArg Subtype.val (hxT ⟨v,j⟩)

end LiuSynthesis

#print axioms LiuSynthesis.eigenvectorAtLevel
