import Conjectures.LanglandsBridges.V4SphericalShortSumsGlobalConstituent

namespace LiuGlobalTransfer.Eis
open PowerSeries
noncomputable section
set_option maxHeartbeats 4300000

abbrev Series := PowerSeries ℂ

variable {A : Type}

def takeCoeff (m : ℕ) : (A → Series) →ₗ[ℂ] (A → ℂ) where
  toFun f x := coeff m (f x)
  map_add' f g := by funext x; simp
  map_smul' z f := by funext x; simp

theorem leading (Φ : A → Series) (nz : Φ ≠ 0) :
    ∃ m : ℕ, takeCoeff m Φ ≠ 0 ∧
      ∀ x : A, ∀ a : Series, coeff m (a*Φ x) = coeff 0 a * coeff m (Φ x) := by
  classical
  have ex : ∃ m, takeCoeff m Φ ≠ 0 := by
    by_contra! h
    apply nz
    funext x
    ext m
    rw [Pi.zero_apply, map_zero]
    exact congrFun (h m) x
  let m := Nat.find ex
  refine ⟨m,Nat.find_spec ex,?_⟩
  intro x a
  rw [coeff_mul, Finset.sum_eq_single (0,m)]
  · rintro ⟨i,j⟩ hij h
    have e : i + j = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have lt : j < m := by
      have hi : i ≠ 0 := fun ei => h (Prod.ext ei (by simp [ei] at e; exact e))
      omega
    have z : takeCoeff j Φ = 0 := not_not.mp (Nat.find_min ex lt)
    change coeff i a * coeff j (Φ x) = 0
    exact mul_eq_zero_of_right _ (congrFun z x)
  · simp

variable [Group A] [TopologicalSpace A]

def packet (Φ : A → Series) :=
  Submodule.span ℂ (Set.range fun a => fun x => Φ (x*a))

def orbit (w : A → ℂ) :=
  Submodule.span ℂ (Set.range fun a => fun x => w (x*a))

omit [TopologicalSpace A] in
theorem pull (m : ℕ) (Φ : A → Series) :
    orbit (takeCoeff m Φ) ≤ (packet Φ).map (takeCoeff m) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact ⟨_,Submodule.subset_span ⟨a,rfl⟩,rfl⟩

theorem smooth (m : ℕ) (Φ : A → Series)
    (smooth : ∀ f ∈ packet Φ, IsLocallyConstant (fun a x => f (x*a))) :
    ∀ g ∈ orbit (takeCoeff m Φ), IsLocallyConstant (fun a x => g (x*a)) := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := pull m Φ hg
  exact (smooth f hf).comp (takeCoeff m)

theorem adm (m : ℕ) (Φ : A → Series)
    (finite : ∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ (d : ℕ) (B : Fin d → A → Series), ∀ f ∈ packet Φ, ∃ (S : Finset A) (r : Fin d → Series),
        S.Nonempty ∧ (∀ a ∈ S, a ∈ J) ∧ ∀ x : A, (∑ a∈S, f (x*a)) = ∑ i, r i * B i x) :
    ∀ J : Subgroup A, IsOpen (J : Set A) → ∃ Y : Submodule ℂ (A → ℂ),
      FiniteDimensional ℂ Y ∧ ∀ g ∈ orbit (takeCoeff m Φ), (∀ j∈J, (fun x => g (x*j))=g) → g∈Y := by
  classical
  intro J hj
  obtain ⟨d,B,avg⟩ := finite J hj
  let basis : Fin d × Fin (m+1) → A → ℂ := fun p x => coeff p.2.val (B p.1 x)
  let Y := Submodule.span ℂ (Set.range basis)
  refine ⟨Y,FiniteDimensional.span_of_finite ℂ (Set.finite_range basis),?_⟩
  intro g hg fx
  obtain ⟨f,hf,ef⟩ := pull m Φ hg
  obtain ⟨S,r,nz,sub,eq⟩ := avg f hf
  have gen (i : Fin d) : (fun x => coeff m (r i * B i x)) ∈ Y := by
    have val : (fun x => coeff m (r i * B i x)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, coeff p.1 (r i) • takeCoeff p.2 (B i) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff_mul]
      rfl
    rw [val]
    refine Y.sum_mem fun p hp => Y.smul_mem _ ?_
    have e : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact Submodule.subset_span ⟨(i,⟨p.2,by omega⟩),rfl⟩
  have mul : (S.card : ℂ) • g = ∑ i, (fun x => coeff m (r i * B i x)) := by
    funext x
    have fixed (a : A) (ha : a ∈ S) : coeff m (f (x*a)) = g x :=
      (congrFun ef (x*a)).trans (congrFun (fx a (sub a ha)) x)
    have h := congrArg (coeff m) (eq x)
    rw [map_sum, map_sum, Finset.sum_congr rfl fixed,Finset.sum_const] at h
    simpa only [Pi.smul_apply,Finset.sum_apply,Nat.cast_smul_eq_nsmul] using h
  have hc : (S.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr nz
  have mem : (S.card : ℂ) • g ∈ Y := by
    rw [mul]
    exact Y.sum_mem fun i _ => gen i
  simpa [smul_smul,hc] using Y.smul_mem (S.card : ℂ)⁻¹ mem

end
#print axioms adm
end LiuGlobalTransfer.Eis
