import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.FifthPower

namespace M25

variable {R S : Type*} [CommRing R] [CommRing S]
    {c x y u v r s m n l k : R}

theorem Diagram.map (h : Diagram c x y u v r s m n l) (f : R →+* S) :
    Diagram (f c) (f x) (f y) (f u) (f v) (f r) (f s) (f m) (f n) (f l) := by
  rcases h with ⟨a,b,d,⟨e,g,i⟩,⟨j,o,q⟩,⟨w,t,z⟩,h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold On at a b d
  refine ⟨?_,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f a
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f b
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f d
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f e
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f g
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f i
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f j
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f o
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f q
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f w
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f t
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f z
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f h₁
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f h₂
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f h₃
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f h₄
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f h₅
  · simpa only [On, rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] using congrArg f h₆

theorem Diagram.of_map (f : R →+* S) (hf : Function.Injective f)
    (h : Diagram (f c) (f x) (f y) (f u) (f v) (f r) (f s) (f m) (f n) (f l)) :
    Diagram c x y u v r s m n l := by
  rcases h with ⟨a,b,d,⟨e,g,i⟩,⟨j,o,q⟩,⟨w,t,z⟩,h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold On at a b d
  refine ⟨?_,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;>
    apply hf <;> simp only [rev, discr, cross, map_add, map_sub, map_mul, map_pow, map_zero,
      map_one, map_ofNat] at * <;> assumption

theorem RootEq.map (h : RootEq c x y u v r m n k) (f : R →+* S) :
    RootEq (f c) (f x) (f y) (f u) (f v) (f r) (f m) (f n) (f k) := by
  unfold RootEq at *
  simpa only [map_mul,map_sub,map_neg,map_pow] using congrArg f h

theorem RootEq.of_map (f : R →+* S) (hf : Function.Injective f)
    (h : RootEq (f c) (f x) (f y) (f u) (f v) (f r) (f m) (f n) (f k)) :
    RootEq c x y u v r m n k := by
  unfold RootEq at *
  apply hf
  simpa only [map_mul,map_sub,map_neg,map_pow] using h

end M25
