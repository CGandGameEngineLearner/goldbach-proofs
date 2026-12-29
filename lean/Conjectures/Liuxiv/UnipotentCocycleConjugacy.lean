import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.LinearMap.Prod
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Group

/-!
# Killing a split cocycle along a descending filtration

Jihao Liu, *Global Langlands functoriality over function fields*,
liuxiv:2612.0205v1, §3, p. 20, end of the proof of Theorem 3.4.

For an idempotent endomorphism of a group, the discrepancy between an
element and its projection defines a cocycle with values in the kernel.
Splitting an associated linear extension kills this discrepancy in one
additive quotient. At each step the subgroup to which we apply this
argument is the conjugate obtained from all preceding steps.
-/

namespace Liuxiv.UnipotentCocycleConjugacy

variable {P K R W : Type*} [Group P] [CommRing K] [Group R] [AddCommGroup W] [Module K W]

/-- The kernel component in the factorization of `b` over the image of `π`. -/
def splitCocycle (π : P →* P) (hπ : ∀ x, π (π x) = π x) (b : P) : π.ker :=
  ⟨b * (π b)⁻¹, by simp [MonoidHom.mem_ker, hπ]⟩

/-- The kernel component is a nonabelian cocycle for conjugation by the image. -/
theorem splitCocycle_mul (π : P →* P) (hπ : ∀ x, π (π x) = π x) (b₁ b₂ : P) :
    (splitCocycle π hπ (b₁ * b₂) : P) =
      (splitCocycle π hπ b₁ : P) * (π b₁ * (splitCocycle π hπ b₂ : P) * (π b₁)⁻¹) := by
  simp only [splitCocycle, map_mul]
  group

theorem splitCocycle_eq_one_iff (π : P →* P) (hπ : ∀ x, π (π x) = π x) (b : P) :
    (splitCocycle π hπ b : P) = 1 ↔ b = π b :=
  mul_inv_eq_one

theorem proj_conj_ker (π : P →* P) {v : P} (hv : v ∈ π.ker) (b : P) :
    π (v⁻¹ * b * v) = π b := by
  have hv' := MonoidHom.mem_ker.mp hv
  simp [hv']

theorem splitCocycle_conj_ker (π : P →* P) (hπ : ∀ x, π (π x) = π x) {v : P}
    (hv : v ∈ π.ker) (b : P) :
    (splitCocycle π hπ (v⁻¹ * b * v) : P) =
      v⁻¹ * (splitCocycle π hπ b : P) * (π b * v * (π b)⁻¹) := by
  simp only [splitCocycle, proj_conj_ker π hv]
  group

/-- Linearization of the affine action on the hyperplane with last coordinate one. -/
def extRep (α : R →* Module.End K W) (c : R → W)
    (hc : ∀ g h : R, c (g * h) = c g + α g (c h)) : R →* Module.End K (W × K) where
  toFun g :=
    { toFun := fun z => (α g z.1 + z.2 • c g, z.2)
      map_add' := by
        intro z z'
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul, Prod.mk_add_mk]
        rw [add_add_add_comm]
      map_smul' := by
        intro t z
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply,
          Prod.smul_mk, smul_add, mul_smul] }
  map_one' := by
    have he := hc 1 1
    rw [one_mul, map_one] at he
    have hz : c 1 = 0 := by
      change c 1 = c 1 + c 1 at he
      exact (add_left_cancel (he.symm.trans (add_zero (c 1)).symm))
    apply LinearMap.ext
    intro z
    change (α 1 z.1 + z.2 • c 1, z.2) = z
    rw [map_one, hz, smul_zero, add_zero]
    rfl
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro z
    change (α (g * h) z.1 + z.2 • c (g * h), z.2) =
      (α g (α h z.1 + z.2 • c h) + z.2 • c g, z.2)
    rw [map_mul, hc, map_add, map_smul, smul_add, add_comm (z.2 • c g), ← add_assoc]
    rfl

/-- A splitting on the last coordinate is exactly an affine fixed point. -/
theorem affine_cocycle_coboundary_iff_splitting (α : R →* Module.End K W) (c : R → W)
    (hc : ∀ g h : R, c (g * h) = c g + α g (c h)) :
    (∃ s : K →ₗ[K] W × K, (s 1).2 = 1 ∧ ∀ g : R, extRep α c hc g (s 1) = s 1) ↔
      (∃ w₀ : W, ∀ g : R, c g = w₀ - α g w₀) := by
  constructor
  · rintro ⟨s, h, hs⟩
    refine ⟨(s 1).1, fun g => ?_⟩
    have hf := congrArg Prod.fst (hs g)
    change α g (s 1).1 + (s 1).2 • c g = (s 1).1 at hf
    rw [h, one_smul, add_comm] at hf
    exact eq_sub_iff_add_eq.mpr hf
  · rintro ⟨w, hw⟩
    let s := (LinearMap.id : K →ₗ[K] K).smulRight ((w, 1) : W × K)
    have he : s 1 = (w, 1) := one_smul K _
    refine ⟨s, by rw [he], fun g => ?_⟩
    rw [he]
    change (α g w + (1 : K) • c g, (1 : K)) = (w, 1)
    rw [one_smul, hw, add_comm, sub_add_cancel]

/-- The kernel cocycle descends through any equivariant additive quotient. -/
theorem induced_quotient_cocycle_law (π : P →* P) (hπ : ∀ x, π (π x) = π x)
    (R' H : Subgroup P) (hR' : ∀ b ∈ R', (splitCocycle π hπ b : P) ∈ H)
    (α : R' →* Module.End K W) (q : H → W) (hq_mul : ∀ x y : H, q (x * y) = q x + q y)
    (hconj_mem : ∀ (b : R') (x : H), π b.1 * x.1 * (π b.1)⁻¹ ∈ H)
    (hq_conj : ∀ (b : R') (x : H), q ⟨π b.1 * x.1 * (π b.1)⁻¹, hconj_mem b x⟩ = α b (q x))
    (b₁ b₂ : R') :
    q ⟨(splitCocycle π hπ (b₁ * b₂).1 : P), hR' _ (b₁ * b₂).2⟩ =
      q ⟨(splitCocycle π hπ b₁.1 : P), hR' _ b₁.2⟩ +
        α b₁ (q ⟨(splitCocycle π hπ b₂.1 : P), hR' _ b₂.2⟩) := by
  rw [← hq_conj, ← hq_mul]
  exact congrArg q (Subtype.ext (splitCocycle_mul π hπ b₁.1 b₂.1))

/-- Lift an affine fixed point to kill the discrepancy modulo the next subgroup. -/
theorem quotient_step_of_linear_splitting (π : P →* P) (hπ : ∀ x, π (π x) = π x)
    (R' H N : Subgroup P) (hR' : ∀ b ∈ R', (splitCocycle π hπ b : P) ∈ H)
    (α : R' →* Module.End K W) (q : H → W)
    (hq_mul : ∀ x y : H, q (x * y) = q x + q y)
    (hq_ker : ∀ x : H, q x = 0 ↔ x.1 ∈ N) (hq_surj : Function.Surjective q)
    (hconj_mem : ∀ (b : R') (x : H), π b.1 * x.1 * (π b.1)⁻¹ ∈ H)
    (hq_conj : ∀ (b : R') (x : H), q ⟨π b.1 * x.1 * (π b.1)⁻¹, hconj_mem b x⟩ = α b (q x))
    (hsplit : ∃ s : K →ₗ[K] W × K, (s 1).2 = 1 ∧ ∀ b : R',
      extRep α (fun r : R' => q ⟨(splitCocycle π hπ r.1 : P), hR' _ r.2⟩)
        (induced_quotient_cocycle_law π hπ R' H hR' α q hq_mul hconj_mem hq_conj) b (s 1) = s 1) :
    ∃ v ∈ H, ∀ b ∈ R', v⁻¹ * (splitCocycle π hπ b : P) * (π b * v * (π b)⁻¹) ∈ N := by
  obtain ⟨w, hw⟩ := (affine_cocycle_coboundary_iff_splitting α _ _).mp hsplit
  obtain ⟨v, hv⟩ := hq_surj w
  have h1 : q 1 = 0 := by
    have h := hq_mul 1 1
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  refine ⟨v.1, v.2, fun b hb => ?_⟩
  let r : R' := ⟨b, hb⟩
  let c : H := ⟨(splitCocycle π hπ r.1 : P), hR' _ r.2⟩
  let z : H := ⟨π r.1 * v.1 * (π r.1)⁻¹, hconj_mem r v⟩
  apply (hq_ker (v⁻¹ * c * z)).mp
  have hcz : q c + q z = q v := by
    have he : q c = w - α r w := hw r
    rw [he, show q z = α r (q v) from hq_conj r v, hv, sub_add_cancel]
  rw [hq_mul, hq_mul, add_assoc, hcz, ← hq_mul, inv_mul_cancel, h1]

/-- Accumulate the conjugations from the successive quotients. The subgroup in
the step hypothesis is precisely the current conjugate of the original one. -/
theorem conjugate_into_section_of_filtration (π : P →* P) (hπ : ∀ x, π (π x) = π x)
    (R : Subgroup P) {n : ℕ} (F : Fin (n + 1) → Subgroup P)
    (h0 : F 0 = π.ker) (hn : F (Fin.last n) = ⊥) (hanti : Antitone F)
    (hstep : ∀ (k : Fin n) (u : P), u ∈ π.ker →
      let R' : Subgroup P := R.map (MulAut.conj u⁻¹).toMonoidHom
      (∀ b ∈ R', (splitCocycle π hπ b : P) ∈ F k.castSucc) →
        ∃ v ∈ F k.castSucc, ∀ b ∈ R',
          v⁻¹ * (splitCocycle π hπ b : P) * (π b * v * (π b)⁻¹) ∈ F k.succ) :
    ∃ v ∈ π.ker, ∀ b ∈ R, v⁻¹ * b * v = π b := by
  have aux (i : Fin (n + 1)) : ∃ u ∈ π.ker, ∀ b ∈ R,
      (splitCocycle π hπ (u⁻¹ * b * u) : P) ∈ F i := by
    induction i using Fin.induction with
    | zero =>
      rw [h0]
      exact ⟨1, π.ker.one_mem, fun _ _ => (splitCocycle π hπ _).2⟩
    | succ k ih =>
      obtain ⟨u, hu, hi⟩ := ih
      let R' := R.map (MulAut.conj u⁻¹).toMonoidHom
      have hR' (b : P) (hb : b ∈ R') : (splitCocycle π hπ b : P) ∈ F k.castSucc := by
        obtain ⟨x, hx, rfl⟩ := hb
        change (splitCocycle π hπ (u⁻¹ * x * u⁻¹⁻¹) : P) ∈ F k.castSucc
        rw [inv_inv]
        exact hi x hx
      obtain ⟨v, hv, hnext⟩ := hstep k u hu hR'
      have hv' : v ∈ π.ker := h0 ▸ hanti (Fin.zero_le k.castSucc) hv
      refine ⟨u * v, π.ker.mul_mem hu hv', fun b hb => ?_⟩
      have hb' : u⁻¹ * b * u ∈ R' := by
        refine ⟨b, hb, ?_⟩
        change u⁻¹ * b * u⁻¹⁻¹ = _
        rw [inv_inv]
      rw [show (u * v)⁻¹ * b * (u * v) = v⁻¹ * (u⁻¹ * b * u) * v by group,
        splitCocycle_conj_ker π hπ hv']
      exact hnext _ hb'
  obtain ⟨v, hv, h⟩ := aux (Fin.last n)
  refine ⟨v, hv, fun b hb => ?_⟩
  have he := h b hb
  rw [hn, Subgroup.mem_bot, splitCocycle_eq_one_iff, proj_conj_ker π hv] at he
  exact he

end Liuxiv.UnipotentCocycleConjugacy
