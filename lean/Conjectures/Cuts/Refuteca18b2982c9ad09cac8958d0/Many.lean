import Mathlib

namespace TS

variable {G : Type} [Group G] (K : Subgroup G)

def reps (b : G) (R : Finset G) : Prop :=
  (∀ a ∈ R, a ∈ DoubleCoset.doubleCoset b K K) ∧
  ∀ a : G, a ∈ DoubleCoset.doubleCoset b K K → ∃! y : ↥R, y.val⁻¹ * a ∈ K

theorem many (b : G) (s : G) (hs : s ∈ K) (hbad : b⁻¹ * s * b ∉ K)
    {ι : Type} [Finite ι] (code : K → ι)
    (hc : ∀ x y : K, code x = code y → b⁻¹ * (x.val⁻¹ * y.val) * b ∈ K) :
    ∃ R : Finset G, reps K b R ∧ 1 < R.card := by
  classical
  let f : K → G ⧸ K := fun x => ↑(x.val * b)
  let A := Set.range f
  choose u hu using (show ∀ a : A, ∃ x : K, f x = a.val from fun a => a.property)
  have hcode : Function.Injective (fun a : A => code (u a)) := by
    intro a c hac
    apply Subtype.ext
    rw [← hu a,← hu c]
    exact QuotientGroup.eq.mpr (by
      simpa only [mul_inv_rev,mul_assoc] using hc (u a) (u c) hac)
  have : Finite A := Finite.of_injective _ hcode
  letI : Fintype A := Fintype.ofFinite A
  let r : A → G := fun a => (u a).val * b
  let R := Finset.univ.image r
  have hr (a : A) : (r a : G ⧸ K) = a.val := hu a
  have hrmem (a : A) : r a ∈ R := Finset.mem_image_of_mem r (Finset.mem_univ _)
  refine ⟨R,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact DoubleCoset.mem_doubleCoset.mpr ⟨(u a).val,(u a).property,1,K.one_mem,(mul_one _).symm⟩
  · intro x hx
    obtain ⟨a,ha,c,hc,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    let z : A := ⟨f ⟨a,ha⟩,⟨⟨a,ha⟩,rfl⟩⟩
    have hz : (r z : G ⧸ K) = ↑(a * b * c) := by
      refine (hr z).trans ?_
      change (↑(a * b) : G ⧸ K) = ↑(a * b * c)
      apply QuotientGroup.eq.mpr
      rw [inv_mul_cancel_left]
      exact hc
    refine ⟨⟨r z,hrmem z⟩,QuotientGroup.eq.mp hz,?_⟩
    rintro ⟨y,hy⟩ h
    apply Subtype.ext
    change y = r z
    change y⁻¹ * (a*b*c) ∈ K at h
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hy
    have he : (r w : G ⧸ K) = ↑(a*b*c) := QuotientGroup.eq.mpr h
    exact congrArg r (Subtype.ext ((hr w).symm.trans (he.trans (hz.symm.trans (hr z)))))
  · let z : A := ⟨f 1,1,rfl⟩
    let w : A := ⟨f ⟨s,hs⟩,⟨s,hs⟩,rfl⟩
    refine Finset.one_lt_card.mpr ⟨r z,hrmem z,r w,hrmem w,?_⟩
    intro h
    have eq : (↑((1 : G) * b) : G ⧸ K) = ↑(s*b) :=
      (hr z).symm.trans ((congrArg (fun x : G => (x : G ⧸ K)) h).trans (hr w))
    rw [one_mul] at eq
    exact hbad (by simpa only [mul_assoc] using QuotientGroup.eq.mp eq)

end TS
