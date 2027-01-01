import Mathlib

theorem SB.orth {k Γ I : Type} [Field k] [CharZero k] [Group Γ] [Fintype I] [DecidableEq I]
    (B : Matrix I I k) (σ : Γ →* (Matrix I I k)ˣ)
    (adj : ∀ A, (∀ g, Commute A (σ g).val) → A.transpose * B = B * A)
    (hc : ∀ A D, (∀ g, Commute A (σ g).val) → (∀ g, Commute D (σ g).val) → Commute A D)
    {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
    (u : Matrix I J k) (v : Matrix J I k) (x : Matrix I L k) (y : Matrix L I k)
    (r : Γ →* (Matrix J J k)ˣ) (t : Γ →* (Matrix L L k)ˣ)
    (hv : v*u=1) (hy : y*x=1) (hz : u*v*(x*y) = 0)
    (hr : ∀ g, (σ g).val*u = u*(r g).val ∧ v*(σ g).val=(r g).val*v)
    (ht : ∀ g, (σ g).val*x = x*(t g).val ∧ y*(σ g).val=(t g).val*y) :
    (v*x=0 ∧ u.transpose * B * x = 0) ∧
      ∀ X : Matrix J L k, (∀ g, (r g).val * X = X * (t g).val) → X = 0 := by
  have hu (g) : Commute (u*v) (σ g).val := by
    show u*v*(σ g).val = (σ g).val*(u*v)
    rw [Matrix.mul_assoc,(hr g).2,← Matrix.mul_assoc,← (hr g).1,Matrix.mul_assoc]
  have hx (g) : Commute (x*y) (σ g).val := by
    show x*y*(σ g).val = (σ g).val*(x*y)
    rw [Matrix.mul_assoc,(ht g).2,← Matrix.mul_assoc,← (ht g).1,Matrix.mul_assoc]
  have hux : u*v*x = 0 := by
    have h := congrArg (fun z : Matrix I I k => z * x) hz
    change u*v*(x*y)*x = 0*x at h
    rwa [Matrix.mul_assoc (u*v),Matrix.mul_assoc x,hy,Matrix.mul_one,Matrix.zero_mul] at h
  have hvx : v*x = 0 := by
    have h := congrArg (fun z : Matrix I L k => v*z) hux
    change v*(u*v*x) = v*0 at h
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,Matrix.mul_zero] at h
  have hxy : x*y*u = 0 := by
    have hh := (hc _ _ hu hx).eq.symm.trans hz
    have h := congrArg (fun z : Matrix I I k => z * u) hh
    change x*y*(u*v)*u = 0*u at h
    rwa [Matrix.mul_assoc (x*y),Matrix.mul_assoc u,hv,Matrix.mul_one,Matrix.zero_mul] at h
  refine ⟨⟨hvx,?_⟩,?_⟩
  · have pr : u*v*u = u := by rw [Matrix.mul_assoc,hv,Matrix.mul_one]
    calc
      _ = (u*v*u).transpose * B * x := by rw [pr]
      _ = 0 := by
        rw [Matrix.transpose_mul,Matrix.mul_assoc u.transpose,adj _ hu,
          Matrix.mul_assoc,Matrix.mul_assoc,hux,Matrix.mul_zero,Matrix.mul_zero]
  · intro X hX
    have huX (g) : Commute (u*X*y) (σ g).val := by
      show u*X*y*(σ g).val = (σ g).val*(u*X*y)
      rw [Matrix.mul_assoc,(ht g).2,← Matrix.mul_assoc,Matrix.mul_assoc u X,
        ← hX g,← Matrix.mul_assoc u,← (hr g).1,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
    have hh := (hc _ _ huX hx).eq
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (u*X),hy,Matrix.mul_one,
      ← Matrix.mul_assoc (x*y),← Matrix.mul_assoc (x*y),hxy,
      Matrix.zero_mul,Matrix.zero_mul] at hh
    have h := congrArg (fun z : Matrix I I k => v*z*x) hh
    change v*(u*X*y)*x = v*0*x at h
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,
      Matrix.mul_assoc,hy,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at h
