import Conjectures.LanglandsBridges.Assembly.ParabolicData
namespace V1Assembly
set_option maxHeartbeats 3000000
variable {T M Λ S : Type} [Group T] [Group M] [CommGroup Λ]

structure MinimalChart (K₀ : Subgroup T) (B : Subgroup T) (P : S → MonoidAlgebra ℂ Λ)
    (n : S → ℕ) (g : ∀ j, Fin (n j) → T) where
  rep : T → B
  l : B →* Λ
  d : B →* ℝ
  dec : ∀ x, (rep x).val⁻¹*x ∈ K₀
  unit : ∀ x : B, x.val ∈ K₀ → l x = 1 ∧ d x = 1
  pos : ∀ x, 0 < d x
  base : ∀ j, (∑ k, monomialWeight l d (rep (g j k))) = P j

def restrictB (B : Subgroup T) (ι : M →* T) : B.comap ι →* B :=
  (ι.comp (B.comap ι).subtype).codRestrict B (fun x => x.property)

theorem minimalDescent (K₀ B : Subgroup T) (P : S → MonoidAlgebra ℂ Λ)
    (n : S → ℕ) (g : ∀ j, Fin (n j) → T) (c : MinimalChart K₀ B P n g)
    (A : Subgroup T) (π : A →* M) (sec : M →* A) (hs : ∀ m, π (sec m) = m)
    (hBA : B ≤ A) (hu : π.ker.map A.subtype ≤ B)
    (triv : ∀ u : B, u.val ∈ π.ker.map A.subtype → c.l u = 1 ∧ c.d u = 1)
    (cap : ∀ a : A, a.val ∈ K₀ → (sec (π a)).val ∈ K₀) :
    let ι := A.subtype.comp sec
    let K := K₀.comap ι
    let R := B.comap ι
    let l := c.l.comp (restrictB B ι)
    let d := c.d.comp (restrictB B ι)
    let lift := fun x => (⟨(c.rep x).val,hBA (c.rep x).property⟩ : A)
    ∃ b : M → R, (∀ x, (b x).val⁻¹*x ∈ K) ∧
      (∀ x : R, x.val ∈ K → l x = 1 ∧ d x = 1) ∧
      (∀ x, 0 < d x) ∧
      (∀ j, (∑ k, MonoidAlgebra.single (l (b (π (lift (g j k)))))
          (d (b (π (lift (g j k)))) : ℂ)) = P j) := by
  intro ι K R l d lift
  have key (x : T) : ι (π (lift x)) * (c.rep x).val⁻¹ ∈ π.ker.map A.subtype := by
    refine ⟨sec (π (lift x)) * (lift x)⁻¹, ?_, rfl⟩
    change π (sec (π (lift x)) * (lift x)⁻¹) = 1
    rw [map_mul, hs, map_inv, mul_inv_cancel]
  let q : T → R := fun x => ⟨π (lift x), by
    change ι (π (lift x)) ∈ B
    simpa using B.mul_mem (hu (key x)) (c.rep x).property⟩
  let b := fun m => q (ι m)
  have dec (m : M) : (b m).val⁻¹*m ∈ K := by
    have h := cap ((lift (ι m))⁻¹ * sec m) (c.dec (ι m))
    rw [map_mul, map_inv, hs] at h
    exact h
  have unit (x : R) (hx : x.val ∈ K) : l x = 1 ∧ d x = 1 :=
    c.unit (restrictB B ι x) hx
  refine ⟨b,dec,unit,fun x => c.pos _,?_⟩
  intro j
  rw [← c.base]
  apply Finset.sum_congr rfl
  intro k _
  let x := g j k
  have h₁ := unit ((b (q x).val)⁻¹ * q x) (dec (q x).val)
  have h₂ := triv (restrictB B ι (q x) * (c.rep x)⁻¹) (key x)
  have same {G H : Type} [Group G] [Monoid H] (f : G →* H) (x y : G)
      (h : f (x⁻¹*y) = 1) : f x = f y := by
    calc
      f x = f x * f (x⁻¹*y) := by rw [h, mul_one]
      _ = f y := by rw [← map_mul,mul_inv_cancel_left]
  have same' {G H : Type} [Group G] [Monoid H] (f : G →* H) (x y : G)
      (h : f (x*y⁻¹) = 1) : f x = f y := by
    calc
      f x = f (x*y⁻¹) * f y := by rw [← map_mul,inv_mul_cancel_right]
      _ = f y := by rw [h, one_mul]
  change MonoidAlgebra.single (l (b (q x).val)) (d (b (q x).val) : ℂ) =
    MonoidAlgebra.single (c.l (c.rep x)) (c.d (c.rep x) : ℂ)
  rw [same l _ _ h₁.1, same d _ _ h₁.2]
  exact congrArg₂ MonoidAlgebra.single (same' c.l _ _ h₂.1)
    (congrArg Complex.ofReal (same' c.d _ _ h₂.2))
#print axioms minimalDescent
end V1Assembly
