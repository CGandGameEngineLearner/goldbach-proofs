import Conjectures.LanglandsBridges.Assembly.FiberTransferShell
import Conjectures.LanglandsBridges.Assembly.ShiftedFlagReuse

open Conjectures.LanglandsBridges.Assembly
namespace LiuEisenstein
noncomputable section
variable {G : Type} [Group G] {Γ M Q : Subgroup G} {n : ℕ} {D : Chart n}

/-- A bound on inducing data only needs to be checked on the supported cells.
The choice of representatives in `induce` need not be the one used to bound the terms. -/
theorem LeviSection.onSupport (S : LeviSection D Γ M Q) (x : D.Ω) (g : G) (a : ℂˣ)
    (b : ℝ) (hb : 0 ≤ b)
    (estimate : ∀ q : Q, q.val⁻¹ * g ∈ M →
      ‖(a : ℂ)‖ * ‖(S.twist x (S.proj q) : ℂ)‖ * ‖S.φ (S.proj q)‖ ≤ b) :
    ‖(a : ℂ) * S.induce x g‖ ≤ b := by
  classical
  by_cases h : ∃ q : Q, q.val⁻¹ * g ∈ M
  · obtain ⟨q,hq⟩ := h
    have e := S.formula x q _ hq
    rw [mul_inv_cancel_left] at e
    rw [e, LeviSection.value, norm_mul, norm_mul, ← mul_assoc]
    exact estimate q hq
  · simp [LeviSection.induce, h, hb]

/-- Use a rational row embedding to count every shell. The remaining bound is on
Levi factors only. At the seed the scalar is recovered from a single lift. -/
theorem LeviSection.shiftedShell (S : LeviSection D Γ M Q)
    (K k V : Type) [Field K] [Field k] [Fintype k]
    (div : K → V →₀ ℤ) (v₀ : V) (d : ℕ) (ι : K →+* HahnSeries ℤ k)
    (m : ℕ) (w : Cosets Γ Q → Fin m → K) (seed : Cosets Γ Q) (j₀ : Fin m)
    (L : Cosets Γ Q → V →₀ ℤ) (shift : Fin m → V →₀ ℤ) (E : V →₀ ℤ)
    (hd : 0 < d) (ht : ∀ x, (div x).sum (fun _ z => z) = 0)
    (ho : ∀ x, div x v₀ = (d : ℤ) * (ι x).order)
    (hsub : ∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat)
    (h0 : div 0 = 0) (h1 : div 1 = 0) (hw : Function.Injective w)
    (hpiv : ∀ i, ∃ j, w i j = 1) (hs : ∀ j, w seed j = if j = j₀ then 1 else 0)
    (hL : ∀ i j, w i j ≠ 0 → ∀ v, L i v ≤ div (w i j) v + shift j v)
    (hE : ∀ j v, shift j v ≤ E v)
    (hgap : ∀ j, j ≠ j₀ → (shift j).sum (fun _ z => z) < (L seed).sum (fun _ z => z))
    (A B : G → ℝ) (r : G → D.Ω → ℝ) (a : G → D.Ω → ℂˣ)
    (hAB : ∀ g, 0 ≤ A g ∧ 0 ≤ B g)
    (hrad : ∀ g x, 0 ≤ r g x ∧ ((Fintype.card k ^ (3*m) : ℕ) : ℝ) * B g * r g x < 1)
    (estimate : ∀ g x (i : Cosets Γ Q) (q : Q), q.val⁻¹ * (i.out.val⁻¹ * g) ∈ M →
      ‖(a g x : ℂ)‖ * ‖(S.twist x (S.proj q) : ℂ)‖ * ‖S.φ (S.proj q)‖ ≤
        A g * (B g * r g x) ^ ((L seed).sum (fun _ z => z) - (L i).sum (fun _ z => z)).toNat)
    (g₀ : G) (u : Q) (hu : u.val⁻¹ * (seed.out.val⁻¹ * g₀) ∈ M)
    (hunit : ∀ x, (a g₀ x : ℂ) * S.value x u = 1)
    (hcont : Continuous (r g₀)) (hsmall : ∀ ε : ℝ, 0 < ε → ∃ x, r g₀ x < ε) :
    ∃ b : ∀ g, ShellBounds S g, ∃ g₀ i₀,
      (∀ i, (b g₀).h i = 0 ↔ i = i₀) ∧ (∀ x, (b g₀).term x i₀ = 1) ∧
      Continuous (b g₀).r ∧ ∀ ε : ℝ, 0 < ε → ∃ x, (b g₀).r x < ε := by
  classical
  obtain ⟨uniq,_,cnt⟩ := ShiftedFlagReuse K k V _ div v₀ d ι m w seed j₀ L shift E
    hd ht ho hsub h0 h1 hw hpiv hs hL hE hgap
  let b : ∀ g, ShellBounds S g := fun g => {
    h := fun i => ((L seed).sum (fun _ z => z) - (L i).sum (fun _ z => z)).toNat
    C := Fintype.card k ^ (m * (3 * ((E.sum (fun _ z => z)) - (L seed).sum (fun _ z => z)).toNat + 1))
    q := Fintype.card k ^ (3*m)
    A := A g
    B := B g
    r := r g
    scale := a g
    hq := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
    hA := (hAB g).1
    hB := (hAB g).2
    count := cnt
    radius := hrad g
    bound := fun x i => S.onSupport x _ _ _ (mul_nonneg (hAB g).1
      (pow_nonneg (mul_nonneg (hAB g).2 (hrad g x).1) _)) (estimate g x i) }
  refine ⟨b,g₀,seed,fun i => (uniq i).2,?_,hcont,hsmall⟩
  intro x
  have e := S.formula x u _ hu
  rw [mul_inv_cancel_left] at e
  unfold ShellBounds.term
  rw [e]
  exact hunit x

#print axioms LeviSection.onSupport
#print axioms LeviSection.shiftedShell
end
end LiuEisenstein
