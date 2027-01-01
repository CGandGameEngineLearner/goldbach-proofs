import Conjectures.LanglandsBridges.V4ParabolicWindowSymbolTransfer.Action
namespace PWS

theorem interpolate {A Ω : Type} [Group A] (Δ D P : Subgroup A) (lab : A → Ω)
    (hl : ∀ x y, lab x = lab y ↔ ∃ γ∈Δ, ∃ a∈D, y = γ*x*a)
    (z : P) (F : P → ℂ) (α : ℂˣ)
    (hz : ∀ x, F (z*x) = α.val * F x)
    (ha : ∀ a : P, a.val∈Δ → ∀ x, F (a*x) = F x)
    (hb : ∀ a : P, a.val∈D → ∀ x, F (x*a) = F x)
    (hs : ∀ T : Finset P, ∃ N : ℕ, ∀ m ≥ N, ∀ x∈T, ∀ y∈T,
      ∀ γ∈Δ, ∀ d∈D, (z^m*x).val = γ*(z^m*y).val*d → γ∈P) :
    ∀ T : Finset P, ∃ m : ℕ, ∃ η : Module.Dual ℂ (Ω →₀ ℂ),
      ∀ x∈T, η (delta lab (z^m*x).val) = F x := by
  classical
  intro T
  obtain ⟨m,hm⟩ := hs T
  let a := fun x : P => lab (z^m*x).val
  have inj (k : ℕ) (x y : P) (e : F (z^k*x) = F (z^k*y)) : F x = F y := by
    induction k with
    | zero => simpa using e
    | succ k ih =>
      rw [pow_succ',mul_assoc,mul_assoc,hz,hz] at e
      exact ih (mul_left_cancel₀ α.ne_zero e)
  have eq (x : P) (hx : x ∈ T) (y : P) (hy : y ∈ T) (e : a x = a y) : F x = F y := by
    obtain ⟨γ,hγ,d,hd,he⟩ := (hl _ _).mp e
    have hg := hm m le_rfl y hy x hx γ hγ d hd he
    have hd' : d ∈ P := by
      have heq : d = (γ * (z^m*x).val)⁻¹ * (z^m*y).val := by rw [he,inv_mul_cancel_left]
      rw [heq]
      exact P.mul_mem (P.inv_mem (P.mul_mem hg (z^m*x).property)) (z^m*y).property
    apply inj m
    have ee : z^m*y = (⟨γ,hg⟩ : P) * (z^m*x) * (⟨d,hd'⟩ : P) := Subtype.ext he
    rw [ee,hb ⟨d,hd'⟩ hd,ha ⟨γ,hg⟩ hγ]
  let q := fun i : Ω => if h : ∃ x∈T, a x = i then F h.choose else 0
  refine ⟨m,Finsupp.linearCombination ℂ q,?_⟩
  intro x hx
  unfold delta
  rw [Finsupp.linearCombination_single,one_smul]
  have h : ∃ y∈T, a y = a x := ⟨x,hx,rfl⟩
  change q (a x) = _
  unfold q
  rw [dif_pos h]
  exact eq _ h.choose_spec.1 _ hx h.choose_spec.2

theorem recurse {A I Ω : Type} [Group A] (Δ D P : Subgroup A) (lab : A → Ω)
    (hl : ∀ x y, lab x = lab y ↔ ∃ γ∈Δ, ∃ a∈D, y = γ*x*a)
    (z : P) (R : I → Finset A) (r : ∀ i, ↥(R i) → P)
    (hr : ∀ i, ∀ a : ↥(R i), (r i a).val⁻¹ * a.val ∈ D)
    [Module (MvPolynomial I ℂ) (Ω →₀ ℂ)]
    (hx : ∀ i x, (MvPolynomial.X i : MvPolynomial I ℂ) • delta lab x = ∑ a∈R i, delta lab (x*a)) :
    ∀ m : ℕ, ∀ i x, (MvPolynomial.X i : MvPolynomial I ℂ) • delta lab (z^m*x).val =
      ∑ a : ↥(R i), delta lab (z^m*(x*r i a)).val := by
  intro m i x
  rw [hx, ← Finset.sum_attach (R i) (fun a => delta lab ((z^m*x).val*a))]
  apply Finset.sum_congr rfl
  intro a _
  have he : lab (z^m*(x*r i a)).val = lab ((z^m*x).val*a.val) := by
    apply (hl _ _).mpr
    refine ⟨1,Δ.one_mem,_,hr i a,?_⟩
    simp only [Subgroup.coe_mul]
    group
  simp only [delta,he]
end PWS