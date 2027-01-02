import Conjectures.LanglandsBridges.Assembly.LiuV4.FrameOrbit
namespace LiuGlobalTransfer.Extension
open ICv
set_option maxHeartbeats 3000000
variable {I J B E A D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field B] [IsAlgClosed B] [Field E] [CommRing A] [CommRing D]
  {S : Set (MvPolynomial (Z I) ℤ)}
  {G₀ : Subgroup (G I B)} {H₀ : Subgroup (G J B)}
noncomputable def shift (s : Equiv.Perm I) (a x : G I A) : G I A :=
  Units.map (Matrix.reindexAlgEquiv A A s.symm).toMonoidHom (a⁻¹ * x * a)
theorem shiftNat (i : A →+* D) (s : Equiv.Perm I) (a x : G I A) :
    mp i (shift s a x) = shift s (mp i a) (mp i x) := by
  unfold shift
  rw [←map_inv,←map_mul,←map_mul]
  rfl

theorem shiftEval (ι : B →+* E) (hG : ∀ g, g∈G₀ ↔ good S g)
    (e : G₀ ≃* H₀) (f : Pol I J) (hf : ∀ x : G₀, applyP f x.val = coord (e x).val)
    (s : Equiv.Perm I) (t : Equiv.Perm J)
    (hs : ∀ x : G₀, ∃ y : G₀, y.val = shift s 1 x.val ∧ (e y).val = shift t 1 (e x).val)
    {x a : G I E} (hx : good S x) (ha : good S a)
    {y b : G J E} (hy : coord y = applyP f x) (hb : coord b = applyP f a) :
    EnvB.mat (applyP f (shift s a x)) true = (shift t b y).val := by
  ext i j
  let P : ∀ {R : Type} [CommRing R], G I R → G I R → R :=
    fun {_} [_] z w => applyP f (shift s w z) (true,i,j) -
      ∑ k, (∑ l, applyP f w (false,t i,l) * applyP f z (true,l,k)) * applyP f w (true,k,t j)
  have h : P x a = 0 := by
    apply spread ι hG (@P) _ _ hx ha
    · intro R D _ _ u z w
      simp only [P,applyP,map_sub,map_sum,map_mul,evmap,shiftNat]
    · intro z w
      obtain ⟨v,hv,hve⟩ := hs (w⁻¹ * z * w)
      rw [map_mul,map_mul,map_inv] at hve
      simp only [shift,inv_one,one_mul,mul_one] at hv hve
      unfold P
      have h1 : shift s w.val z.val = v.val := hv.symm
      rw [h1,hf,hf,hf,hve]
      apply sub_eq_zero.mpr
      change ((e w).val.inv * (e z).val.val * (e w).val.val) (t i) (t j) = _
      simp only [Matrix.mul_apply]
      rfl
  unfold P at h
  rw [← hy,← hb] at h
  apply (sub_eq_zero.mp h).trans
  change _ = (b.inv * y.val * b.val) (t i) (t j)
  simp only [Matrix.mul_apply]
  rfl
end LiuGlobalTransfer.Extension
