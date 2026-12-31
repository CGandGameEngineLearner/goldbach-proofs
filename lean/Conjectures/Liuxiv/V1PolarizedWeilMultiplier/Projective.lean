import Conjectures.Liuxiv.StoneVonNeumannWeilSp

namespace WeilPM

variable {X V G : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype V]
  [AddCommGroup V] [Group G]
  {W : V → Matrix X X ℂ}
  (b : Module.Basis V ℂ (Matrix X X ℂ)) (hb : ∀ u, b u = W u)

include hb in
theorem scalar (A B : Matrix.GeneralLinearGroup X ℂ)
    (T : V → Matrix X X ℂ)
    (ha : ∀ v, A.val * W v = T v * A.val)
    (hB : ∀ v, B.val * W v = T v * B.val) :
    ∃ c : ℂˣ, B.val = (c : ℂ) • A.val := by
  obtain ⟨c,hc⟩ := WeylSp.scalarCommutant b (A.inv * B.val) (by
    intro u
    have hh : A.inv * T u = W u * A.inv := by
      conv_lhs => rw [← mul_one (T _),← A.val_inv,← mul_assoc (T _) _ _,← ha]
      rw [← mul_assoc,← mul_assoc,A.inv_val,one_mul]
    rw [hb,mul_assoc,hB,← mul_assoc,hh,mul_assoc])
  have hunit : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hc
    have he := congrArg (fun M => A.val * M * B.inv) hc
    rw [← mul_assoc,A.val_inv,one_mul,B.val_inv,mul_zero,zero_mul] at he
    exact one_ne_zero he
  refine ⟨Units.mk0 c hunit,?_⟩
  have he := congrArg (fun M => A.val * M) hc
  rw [← mul_assoc,A.val_inv,one_mul,mul_smul_comm,mul_one] at he
  exact he

include hb in
theorem projective (c : V → V → ℂˣ) (hw0 : W 0 = 1)
    (hw : ∀ u v, W u * W v = (c u v : ℂ) • W (u+v))
    (s : G → V → V) (s1 : ∀ v, s 1 v = v)
    (sm : ∀ g h v, s (g*h) v = s g (s h v))
    (sz : ∀ g, s g 0 = 0)
    (sa : ∀ g u v, s g (u+v) = s g u + s g v)
    (a : G → V → ℂˣ)
    (ha : ∀ g u v, a g u * a g v * c (s g u) (s g v) = c u v * a g (u + v))
    (hm : ∀ g h v, a (g * h) v = a g (s h v) * a h v) :
    ∃ (U : G → Matrix.GeneralLinearGroup X ℂ) (m : G → G → ℂˣ),
      U 1 = 1 ∧
      (∀ g v, (U g).val * W v = (a g v : ℂ) • (W (s g v) * (U g).val)) ∧
      (∀ g h, (U g).val * (U h).val = (m g h : ℂ) • (U (g * h)).val) ∧
      (∀ g h l, m g h * m (g * h) l = m h l * m g (h * l)) ∧
      (∀ g h, (Fintype.card X : ℂ) * (m g h : ℂ) =
        Matrix.trace ((U g).val * (U h).val * ((U (g * h))⁻¹).val)) := by
  classical
  let T := fun g v => (a g v : ℂ) • W (s g v)
  have exist (g : G) : ∃ U : Matrix.GeneralLinearGroup X ℂ,
      (g = 1 → U = 1) ∧ ∀ v, U.val * W v = T g v * U.val := by
    by_cases e : g = 1
    · subst g
      refine ⟨1,fun _ => rfl,?_⟩
      intro v
      have h := hm 1 1 v
      rw [one_mul,s1] at h
      have h1 : a 1 v = 1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
      simp [T,h1,s1]
    have h0 : a g 0 = 1 := by
      have h := ha g 0 0
      rw [sz,zero_add,mul_comm (c 0 0)] at h
      exact mul_left_cancel (mul_right_cancel (h.trans (by rw [mul_one])))
    have ta : T g 0 = 1 := by simp [T,h0,sz,hw0]
    have tm (u v : V) : T g u * T g v = (c u v : ℂ) • T g (u+v) := by
      unfold T
      rw [smul_mul_assoc, mul_smul_comm, hw, sa, smul_smul, smul_smul, smul_smul,
        ← Units.val_mul, ← Units.val_mul, ha, Units.val_mul]
    obtain ⟨U,hU⟩ := WeylSp.conjugate (fun u v => (c u v : ℂ)) b hb hw0 hw (T g) ta tm
    exact ⟨U, fun z => (e z).elim,hU⟩
  choose U h1 hu using exist
  have pair (g h : G) : ∃ c : ℂˣ, (U g).val * (U h).val = (c : ℂ) • (U (g*h)).val := by
    apply scalar b hb (U (g*h)) (U g * U h) (T (g*h)) (hu _)
    intro v
    change (U g).val * (U h).val * W v = T _ _ * ((U g).val * (U h).val)
    rw [mul_assoc,hu,← mul_assoc]
    dsimp only [T]
    rw [mul_smul_comm, hu, smul_mul_assoc,smul_mul_assoc,hm,sm,Units.val_mul]
    simp only [T, smul_mul_assoc, mul_assoc, smul_smul, mul_comm (a h v : ℂ)]
  choose m hmul using pair
  refine ⟨U,m,h1 1 rfl,fun g v => (hu g v).trans (smul_mul_assoc ..),hmul,?_,?_⟩
  · intro g h l
    have e := mul_assoc (U g).val (U h).val (U l).val
    rw [hmul,hmul,smul_mul_assoc,mul_smul_comm,hmul,hmul,smul_smul,smul_smul,mul_assoc g] at e
    apply Units.ext
    simp only [Units.val_mul]
    exact smul_left_injective ℂ (U (g * (h * l))).ne_zero e
  · intro g h
    rw [hmul,smul_mul_assoc]
    change _ = Matrix.trace ((m g h : ℂ) • ((U (g*h)).val * (U (g*h)).inv))
    rw [Units.val_inv,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,mul_comm]

end WeilPM
