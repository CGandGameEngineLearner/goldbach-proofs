import Conjectures.LanglandsBridges.DistinguishedSheetExcursion

noncomputable section
namespace Liuxiv.SatakeCycleCoefficients
open scoped TensorProduct Classical

variable {k V W U : Type} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U]

def cross (P : Module.End k V) (Q : Module.End k W) : V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  (TensorProduct.comm k V W).toLinearMap.comp
    (1 - (2 : k) • TensorProduct.map P Q : Module.End k (V ⊗[k] W))

def total (P : Module.End k V) (Q : Module.End k W) : Module.End k (V ⊗[k] W) :=
  TensorProduct.map P (1 - Q : Module.End k W) +
    TensorProduct.map (1 - P : Module.End k V) Q

omit [CharZero k] in
private theorem cross_pure (P : Module.End k V) (Q : Module.End k W) (x : V) (y : W) :
    cross P Q (x ⊗ₜ[k] y) = y ⊗ₜ[k] x - (2 : k) • (Q y ⊗ₜ[k] P x) := by
  simp [cross, TensorProduct.map_tmul]

omit [CharZero k] in
private theorem total_pure (P : Module.End k V) (Q : Module.End k W) (x : V) (y : W) :
    total P Q (x ⊗ₜ[k] y) = P x ⊗ₜ[k] (y - Q y) + (x - P x) ⊗ₜ[k] Q y := by
  simp [total, TensorProduct.map_tmul]

theorem coherence (P : Module.End k V) (Q : Module.End k W) (R : Module.End k U)
    (p : P * P = P) (q : Q * Q = Q) (r : R * R = R) :
    total P Q * total P Q = total P Q ∧
    (cross Q P).comp (cross P Q) = LinearMap.id ∧
    (∀ (f : Module.End k V) (g : Module.End k W), Commute P f → Commute Q g →
      (cross P Q).comp (TensorProduct.map f g) =
        (TensorProduct.map g f).comp (cross P Q)) ∧
    ∀ z : V ⊗[k] (W ⊗[k] U),
      cross P (total Q R) z =
        (TensorProduct.assoc k W U V).symm
          (TensorProduct.map (LinearMap.id : W →ₗ[k] W) (cross P R)
            ((TensorProduct.assoc k W V U)
              (TensorProduct.map (cross P Q) (LinearMap.id : U →ₗ[k] U)
                ((TensorProduct.assoc k V W U).symm z)))) := by
  have _char := (inferInstance : CharZero k)
  have _idempotents := And.intro q r
  have twice {M : Type} [AddCommGroup M] [Module k M] (a : M) : (2 : k) • a = a + a := by
    rw [← one_add_one_eq_two, add_smul, one_smul]
  have hp (x : V) : P (P x) = P x := DFunLike.congr_fun p x
  have hq (y : W) : Q (Q y) = Q y := DFunLike.congr_fun q y
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply TensorProduct.ext'
    intro x y
    rw [mul_apply_eq_comp, total_pure, map_add, total_pure, total_pure]
    simp [hp, hq]
  · apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, cross_pure, map_sub, hp, hq,
      LinearMap.id_apply, twice, map_add]
    abel
  · intro f g hf hg
    apply TensorProduct.ext'
    intro x y
    have hfx : P (f x) = f (P x) := DFunLike.congr_fun hf.eq x
    have hgy : Q (g y) = g (Q y) := DFunLike.congr_fun hg.eq y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, cross_pure, map_sub, map_smul,
      hfx, hgy]
  · intro z
    induction z using TensorProduct.inductionOn with
    | add z t hz ht => simp only [map_add, hz, ht]
    | tmul x y =>
      induction y using TensorProduct.inductionOn with
      | add y t hy ht => simp only [TensorProduct.tmul_add, map_add, hy, ht]
      | tmul y u =>
        simp only [cross_pure, total_pure, TensorProduct.assoc_symm_tmul,
          TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply, map_sub,
          map_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.add_tmul,
          TensorProduct.tmul_add, hp, twice]
        module

variable {G X : Type} [Group G] [Fintype X] [MulAction G X]
    (o : X) (ρ : MulAction.stabilizer G o →* Module.End k V)

def put (v : V) : X → V := fun x => if x = o then v else 0

def grading (X : Type) (P : Module.End k V) : Module.End k (X → V) :=
  LinearMap.pi fun x => P.comp (LinearMap.proj x)

omit [CharZero k] in
private theorem cancel_cycle {D T : Type} [AddCommGroup D] [Module k D] [AddCommGroup T]
    [Module k T] (B : D →ₗ[k] T) (C : T →ₗ[k] D) (N : Module.End k D)
    (h : C.comp B = LinearMap.id) (n : ℕ) :
    (((B.comp N).comp C : Module.End k T)^n) ∘ₗ B.comp N = B.comp (N^(n+1)) := by
  induction n with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ n ih =>
    rw [pow_succ']
    apply LinearMap.ext
    intro z
    have he := LinearMap.congr_fun ih z
    simp only [LinearMap.comp_apply] at he ⊢
    rw [mul_apply_eq_comp, he]
    change B (N (C (B _))) = _
    rw [show ∀ y, C (B y) = y from fun y => LinearMap.congr_fun h y, pow_succ' N (n+1)]
    rfl

omit [CharZero k] in
private theorem left_power (T : Module.End k V) (n : ℕ) :
    (TensorProduct.map T (LinearMap.id : W →ₗ[k] W) : Module.End k (V ⊗[k] W)) ^ n =
      TensorProduct.map (T ^ n) (LinearMap.id : W →ₗ[k] W) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    apply TensorProduct.ext'
    intro x y
    rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    apply TensorProduct.ext'
    intro x y
    simp only [mul_apply_eq_comp, TensorProduct.map_tmul, LinearMap.id_apply]

theorem returnMap (r : X → G) (base : r o = 1) (sectionEq : ∀ x, r x • o = x)
    (P : Module.End k V) (Q : Module.End k W)
    (p : P * P = P) (q : Q * Q = Q) (even : ∀ h, Commute P (ρ h)) :
    ∃ A : G →* Module.End k (X → V),
      (∀ (g : G) x (h : MulAction.stabilizer G o), g * r x = r (g • x) * h.val →
        ∀ f, A g f (g • x) = ρ h (f x)) ∧
      (∀ g, Commute (grading X P) (A g)) ∧
      ∀ (g : G) (n d : ℕ) (s : kˣ) (h : MulAction.stabilizer G o),
        g ^ (n+1) = h.val →
        let N := TensorProduct.map (((s : k)⁻¹ ^ d) • A g) (LinearMap.id : W →ₗ[k] W)
        let B := cross (grading X P) Q
        let C := cross Q (grading X P)
        let step := B.comp N
        ((step.comp C : Module.End k (W ⊗[k] (X → V))) ^ n) ∘ₗ step =
          B.comp (TensorProduct.map (((((s : k) ^ (n+1))⁻¹) ^ d) • A h.val)
            (LinearMap.id : W →ₗ[k] W)) ∧
        ∀ (v : V) (w : W),
          ((step.comp C : Module.End k (W ⊗[k] (X → V))) ^ n)
            (step (put o v ⊗ₜ[k] w)) =
          (((s : k) ^ (n+1))⁻¹ ^ d) • B (put o (ρ h v) ⊗ₜ[k] w) := by
  obtain ⟨A, ⟨hA, _⟩, _⟩ := Conjectures.LanglandsBridges.DistinguishedSheetExcursion
    k G X V o r base sectionEq ρ
  have hput (h : MulAction.stabilizer G o) (v : V) : A h.val (put o v) = put o (ρ h v) :=
    (Sheets.action o r base sectionEq ρ A hA).2.1 h v
  have hP : grading X P * grading X P = grading X P := by
    apply LinearMap.ext
    intro x
    funext j
    exact DFunLike.congr_fun p (x j)
  refine ⟨A, hA, ?_, ?_⟩
  · intro g
    apply LinearMap.ext
    intro f
    funext y
    obtain ⟨x, rfl⟩ : ∃ x, g • x = y := ⟨_, smul_inv_smul g y⟩
    let h : MulAction.stabilizer G o := ⟨(r (g • x))⁻¹ * (g * r x), by
      change ((r (g • x))⁻¹ * (g * r x)) • o = o
      rw [mul_smul, mul_smul, sectionEq, inv_smul_eq_iff, sectionEq]⟩
    have he : g * r x = r (g • x) * h.val := (mul_inv_cancel_left _ _).symm
    change P (A g f (g • x)) = A g (grading X P f) (g • x)
    rw [hA g x h he, hA g x h he]
    exact DFunLike.congr_fun (even h).eq (f x)
  · intro g n d s h hg N B C step
    have hCB : C.comp B = LinearMap.id := (coherence (grading X P) Q P hP q p).2.1
    have he : N ^ (n+1) = TensorProduct.map (((((s : k) ^ (n+1))⁻¹) ^ d) • A h.val)
        (LinearMap.id : W →ₗ[k] W) := by
      unfold N
      rw [left_power, smul_pow, ← map_pow, hg, ← pow_mul, Nat.mul_comm d, pow_mul, inv_pow]
    have hmap := cancel_cycle B C N hCB n
    rw [he] at hmap
    refine ⟨hmap, ?_⟩
    intro v w
    have ht := LinearMap.congr_fun hmap (put o v ⊗ₜ[k] w)
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.smul_apply, hput, ← TensorProduct.smul_tmul', map_smul] at ht
    exact ht

end Liuxiv.SatakeCycleCoefficients
end
