
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.SecondGL2
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetStabilization

/-! # Both Borel subgroups, Levi actions and positivity for GL₂

The principal congruence filtration is required to be a compact-open basis in the
chosen topology. All root group and factorization conditions of Positive are proved.
-/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.RankTwo
open Matrix Casselman

variable {K R : Type*} [Field K] [CommRing R]

abbrev T (K : Type*) [Field K] := Kˣ × Kˣ

def torus : T K →* GL₂ K where
  toFun m := diag m.1 m.2
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [diag]
  map_mul' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [diag]

structure Root (K : Type*) [Field K] where
  e : K → GL₂ K
  zero : e 0 = 1
  add : ∀ x y, e (x + y) = e x * e y
  stable : ∀ (m : T K) x, ∃ y, torus m * e x = e y * torus m

def plus : Root K where
  e := up
  zero := by ext i j; fin_cases i <;> fin_cases j <;> simp [up]
  add x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [up, add_comm]
  stable m x := ⟨_, up_diag m.1 m.2 x⟩

def minus : Root K where
  e := down
  zero := by ext i j; fin_cases i <;> fin_cases j <;> simp [down]
  add x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [down]
  stable m x := ⟨_, down_diag m.1 m.2 x⟩

namespace Root
variable (r : Root K)

theorem inv (x : K) : (r.e x)⁻¹ = r.e (-x) := by
  rw [inv_eq_iff_mul_eq_one, ← r.add, add_neg_cancel, r.zero]

def borel : Subgroup (GL₂ K) where
  carrier := {g | ∃ x m, g = r.e x * torus m}
  one_mem' := ⟨0, 1, by rw [r.zero, map_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨x,m,rfl⟩ ⟨y,t,rfl⟩
    obtain ⟨z,h⟩ := r.stable m y
    exact ⟨x+z,m*t,by rw [r.add, map_mul, ← mul_assoc, mul_assoc (r.e x), h, ← mul_assoc,
      mul_assoc (r.e x * _)]⟩
  inv_mem' := by
    rintro _ ⟨x,m,rfl⟩
    obtain ⟨y,h⟩ := r.stable m⁻¹ (-x)
    exact ⟨y,m⁻¹,by rw [DivisionMonoid.mul_inv_rev, r.inv, ← map_inv, h]⟩

def radical : Subgroup r.borel where
  carrier := {g | ∃ x, g.val = r.e x}
  one_mem' := ⟨0,r.zero.symm⟩
  mul_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [Subgroup.coe_mul, hx, hy, r.add]⟩
  inv_mem' := by
    rintro a ⟨x,hx⟩
    exact ⟨-x,by rw [Subgroup.coe_inv, hx, r.inv]⟩

theorem normal : r.radical.Normal := by
  constructor
  rintro u ⟨x,hx⟩ g
  obtain ⟨v,m,hg⟩ := g.property
  obtain ⟨y,hy⟩ := r.stable m x
  refine ⟨y, ?_⟩
  change g.val * u.val * g.val⁻¹ = _
  rw [mul_inv_eq_iff_eq_mul, hx, hg, mul_assoc, hy, ← mul_assoc, ← r.add, add_comm v,
    r.add, mul_assoc]

def parabolic (d : T K →* ℂˣ) : Parabolic (GL₂ K) (T K) where
  P := r.borel
  U := r.radical
  normal := r.normal
  m := torus.codRestrict r.borel (fun m => ⟨0,m,by rw [r.zero, one_mul]⟩)
  d := d

def root (d : T K →* ℂˣ) (x : K) : (r.parabolic d).U :=
  ⟨⟨r.e x, x, 1, by rw [map_one, mul_one]⟩, x, rfl⟩

end Root

namespace Chart

variable (C : Chart R K) [IsLocalRing R] [TopologicalSpace (GL₂ K)]

def positiveElement (d : T K →* ℂˣ) : (plus.parabolic d).P :=
  (plus.parabolic d).m (C.z,1)

def negativeElement (d : T K →* ℂˣ) : (minus.parabolic d).P :=
  ((minus.parabolic d).m (C.z,1))⁻¹

theorem positive (d : T K →* ℂˣ) (L : Levels (GL₂ K))
    (hL : ∀ i, (L.K i).toSubgroup = C.group (i+1)) :
    Positive (plus.parabolic d) L (C.positiveElement d) where
  factor i k g hg := by
    change g ∈ (L.K i).toSubgroup at hg
    rw [hL] at hg
    obtain ⟨x,hx,b,hb,e⟩ := C.factor (Nat.succ_pos i) k hg
    refine ⟨plus.root d (C.f x), b, ?_, e, up (C.f (C.π*x)), ?_, ?_⟩
    · rw [← hL] at hb
      exact hb
    · change _ ∈ (L.K i).toSubgroup
      rw [hL]
      exact C.up_group (dvd_mul_of_dvd_right hx _)
    · change a C.z * up (C.f x) = _ * a C.z
      rw [a_up, map_mul]
      rfl
  contract i u := by
    obtain ⟨x,hx⟩ := u.property
    obtain ⟨b,hb⟩ := C.clear_level x (i+1)
    refine ⟨b,fun k hk => ?_⟩
    obtain ⟨y,hy,e⟩ := hb k hk
    refine ⟨up (C.f y), ?_, ?_⟩
    · change _ ∈ (L.K i).toSubgroup
      rw [hL]
      exact C.up_group hy
    · change a C.z ^ k * (u.val : GL₂ K) = up (C.f y) * a C.z ^ k
      rw [hx]
      exact (pow_up C.z x k).trans (by rw [e])
  central m := by
    exact (Commute.all (C.z, (1 : Kˣ)) m).map (plus.parabolic d).m

theorem negative (d : T K →* ℂˣ) (L : Levels (GL₂ K))
    (hL : ∀ i, (L.K i).toSubgroup = C.group (i+1)) :
    Positive (minus.parabolic d) L (C.negativeElement d) where
  factor i k g hg := by
    change g ∈ (L.K i).toSubgroup at hg
    rw [hL] at hg
    obtain ⟨x,hx,b,hb,e⟩ := C.factorOpposite (Nat.succ_pos i) k hg
    refine ⟨minus.root d (C.f x), b, ?_, e, down (C.f (C.π*x)), ?_, ?_⟩
    · rw [← hL] at hb
      exact hb
    · change _ ∈ (L.K i).toSubgroup
      rw [hL]
      exact C.down_group (dvd_mul_of_dvd_right hx _)
    · change (a C.z)⁻¹ * down (C.f x) = _ * (a C.z)⁻¹
      rw [map_mul]
      have e' := inv_down C.z (C.f x) 1
      rw [pow_one, pow_one] at e'
      exact e'
  contract i u := by
    obtain ⟨x,hx⟩ := u.property
    obtain ⟨b,hb⟩ := C.clear_level x (i+1)
    refine ⟨b,fun k hk => ?_⟩
    obtain ⟨y,hy,e⟩ := hb k hk
    refine ⟨down (C.f y), ?_, ?_⟩
    · change _ ∈ (L.K i).toSubgroup
      rw [hL]
      exact C.down_group hy
    · change (a C.z)⁻¹ ^ k * (u.val : GL₂ K) = down (C.f y) * (a C.z)⁻¹ ^ k
      rw [hx]
      exact (inv_down C.z x k).trans (by rw [e])
  central m :=
    ((Commute.all (C.z, (1 : Kˣ)) m).map (minus.parabolic d).m).inv_left

end Chart
end LanglandsAutomorphic.TateAndAdjoint.RankTwo
