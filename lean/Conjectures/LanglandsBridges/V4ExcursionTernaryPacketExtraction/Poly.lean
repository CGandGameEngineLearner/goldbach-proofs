import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Defs
namespace ETP
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] {n d : ℕ} {L : Subgroup (Mat k n)ˣ}
    {W : Subgroup Γ} {τ : Γ →* Equiv.Perm (Fin n)} {δ : Γ →* MulAut L}
    {S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d}

variable {m r : ℕ} {f g : (Fin m → L) → k}
theorem pc (c : k) : pol L (m := m) (fun _ => c) :=
  ⟨MvPolynomial.C c,fun x => by rw [MvPolynomial.eval_C]⟩

theorem px (i : Fin m) (z : Ind n) : pol L (fun x => co (x i).val z) :=
  ⟨MvPolynomial.X (i,z),fun x => by rw [MvPolynomial.eval_X]⟩

theorem pm (hf : pol L f) (hg : pol L g) : pol L (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun x => by simp only [map_mul,hp,hq]⟩

theorem ps {ι : Type} [Fintype ι] (f : ι → (Fin m → L) → k)
    (h : ∀ i, pol L (f i)) : pol L (fun x => ∑ i, f i x) := by
  unfold pol at h
  choose p hp using h
  exact ⟨∑ i, p i,fun x => by rw [map_sum]; simp_rw [hp]⟩

theorem pcx (hf : pol L f) (g : (Fin r → L) → Fin m → L)
    (hg : ∀ i z, pol L (fun x => co (g x i).val z)) : pol L (fun x => f (g x)) := by
  obtain ⟨p,hp⟩ := hf
  unfold pol at hg
  choose q hq using hg
  refine ⟨MvPolynomial.bind₁ (fun a : Fin m × Ind n => q a.1 a.2) p,fun x => ?_⟩
  change f (g x) = _
  dsimp only at hq
  rw [hp, ← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
  simp_rw [MvPolynomial.aeval_eq_eval, hq]

theorem pre (hf : pol L f) (s : Fin m → Fin r) : pol L (fun x => f (x ∘ s)) :=
  pcx hf _ (fun i z => px (s i) z)

theorem bire {y : Fin r → Γ} {s : Fin m → Fin r} (hf : bi δ (y ∘ s) f) :
    bi δ y (fun x => f (x ∘ s)) :=
  ⟨pre hf.1 _,fun a b x => hf.2 a b (x ∘ s)⟩

theorem bim {y : Fin m → Γ} (hf : bi δ y f) (hg : bi δ y g) :
    bi δ y (fun x => f x * g x) :=
  ⟨pm hf.1 hg.1,fun a b x => by simp only [hf.2, hg.2]⟩

theorem actEq (H : Rules W τ δ S) (g : Γ) (a : L) :
    (δ g a).val.val = Matrix.of (fun i j => a.val.val (τ g⁻¹ i) (τ g⁻¹ j)) :=
  Matrix.ext (H.act g a)

set_option maxHeartbeats 400000 in
theorem liftBi (H : Rules W τ δ S) {y : Fin m → Γ} (hf : reg τ y f) :
    bi δ (base 1 y) (liftF δ y f) := by
  constructor
  · apply pcx hf.1 (fun x i => x i.succ * δ (y i) (x 0)⁻¹)
    rintro i ⟨q,j,l⟩
    cases q
    · change pol L (fun x => ((δ (y i) (x 0)⁻¹).val.inv * (x i.succ).val.inv) j l)
      have ha (b : L) : (δ (y i) b⁻¹).val.inv = (δ (y i) b).val.val := by
        rw [map_inv]
        rfl
      simp_rw [ha, Matrix.mul_apply, H.act]
      exact ps _ fun u => pm (px 0 (true,τ (y i)⁻¹ j,τ (y i)⁻¹ u)) (px i.succ (false,u,l))
    · change pol L (fun x => ((x i.succ).val.val * (δ (y i) (x 0)⁻¹).val.val) j l)
      simp_rw [Matrix.mul_apply, H.act]
      exact ps _ fun u => pm (px i.succ (true,j,u)) (px 0 (false,τ (y i)⁻¹ u,τ (y i)⁻¹ l))
  · intro a b x
    apply hf.2 a
    intro i
    rw [← show (δ (y i) a⁻¹).val.val =
      Matrix.of (fun s r => a.val.inv (τ (y i)⁻¹ s) (τ (y i)⁻¹ r)) from actEq H _ _]
    change _ = ((a * (x i.succ * δ (y i) (x 0)⁻¹) * δ (y i) a⁻¹ : L).val.val)
    refine congrArg (fun z : L => z.val.val) ?_
    simp only [base_succ,base_zero,map_one,MulAut.one_apply,mul_inv_rev,map_mul,map_inv]
    group

end
end ETP
