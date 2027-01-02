import Conjectures.LanglandsBridges.Assembly.LiuV4.Spread
namespace LiuGlobalTransfer.Extension
open ICv MvPolynomial
set_option maxHeartbeats 3000000
variable {I J B E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field B] [IsAlgClosed B] [Field E]
  {S : Set (MvPolynomial (Z I) ℤ)} {T : Set (MvPolynomial (Z J) ℤ)}
  {G₀ : Subgroup (G I B)} {H₀ : Subgroup (G J B)}

theorem cancel (ι : B →+* E) (hG : ∀ g, g∈G₀ ↔ good S g)
    (e : G₀ ≃* H₀) (f : Pol I J) (b : Pol J I)
    (hf : ∀ x : G₀, applyP f x.val = coord (e x).val)
    (hb : ∀ y : H₀, applyP b y.val = coord (e.symm y).val)
    {x : G I E} (hx : good S x) {y : G J E} (hy : coord y = applyP f x) :
    applyP b y = coord x := by
  funext i
  let P : ∀ {A : Type} [CommRing A], G I A → G I A → A :=
    fun {_} [_] z _ => eval₂Hom (Int.castRingHom _) (applyP f z) (b i) - coord z i
  have h : P x x = 0 := by
    apply spread ι hG (@P) _ _ hx hx
    · intro A D _ _ u z w
      have hp : (fun j => u (applyP f z j)) = applyP f (mp u z) := funext fun _ => evmap u z _
      unfold P
      rw [map_sub,MvPolynomial.map_eval₂Hom,hp,RingHom.ext_int (u.comp _) (Int.castRingHom D)]
      unfold coord
      split <;> rfl
    · intro z _
      unfold P
      rw [hf]
      apply sub_eq_zero.mpr
      have ht := congrFun (hb (e z)) i
      rw [e.symm_apply_apply] at ht
      exact ht
  unfold P at h
  rw [← hy] at h
  exact sub_eq_zero.mp h

theorem mul (ι : B →+* E) (hG : ∀ g, g∈G₀ ↔ good S g)
    (e : G₀ ≃* H₀) (f : Pol I J) (hf : ∀ x : G₀, applyP f x.val = coord (e x).val)
    {x y : G I E} (hx : good S x) (hy : good S y)
    {a b : G J E} (ha : coord a = applyP f x) (hb : coord b = applyP f y) :
    EnvB.mat (applyP f (x*y)) true = (a*b).val := by
  ext i j
  let P : ∀ {A : Type} [CommRing A], G I A → G I A → A :=
    fun {_} [_] z w => applyP f (z*w) (true,i,j) -
      ∑ k, applyP f z (true,i,k) * applyP f w (true,k,j)
  have h : P x y = 0 := by
    apply spread ι hG (@P) _ _ hx hy
    · intro A D _ _ u z w
      simp only [P,applyP,map_sub,map_sum,map_mul,evmap]
    · intro z w
      unfold P
      rw [hf,hf,← Subgroup.coe_mul,hf,map_mul]
      exact sub_eq_zero.mpr Matrix.mul_apply
  unfold P at h
  rw [← ha,← hb] at h
  exact (sub_eq_zero.mp h).trans (Matrix.mul_apply (M := a.val) (N := b.val)).symm
end LiuGlobalTransfer.Extension
