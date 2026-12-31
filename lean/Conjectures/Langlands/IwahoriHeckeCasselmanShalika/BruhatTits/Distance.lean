
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.Vertices



namespace LFInfra.BruhatTits
namespace Tree
noncomputable section
open Matrix
open scoped Matrix
variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

/-- A simultaneous basis for the pair, up to separate homotheties. -/
def Framed (x y : Vertex R F) (m : ℕ) : Prop :=
  ∃ g : G F, x = point R g ∧ y = point R (g * ray F hp m)

theorem framed_normal (a b : G F) (m : ℕ) :
    Framed hp (point R a) (point R b) m ↔
      ∃ (d : ℤ) (u v : G R), a⁻¹ * b = central (uniform F hp ^ d) *
        (embed F u * ray F hp m * embed F v) := by
  constructor
  · rintro ⟨g,h,k⟩
    obtain ⟨c,u,rfl⟩ := point_eq.mp h
    obtain ⟨e,v,rfl⟩ := point_eq.mp k.symm
    obtain ⟨d,t,ht⟩ := unit_power hp (c * e)
    refine ⟨d,GeneralLinearGroup.scalar _ t * u,v,?_⟩
    rw [mul_assoc a, mul_assoc a, inv_mul_cancel_left,
      mul_assoc (central c), ← mul_assoc _ (central e),
      ← central_comm e, ← mul_assoc, ← map_mul, mul_comm e c, ht, map_mul, map_mul (embed F),
      embed_central]
    simp only [mul_assoc]
  · rintro ⟨d,u,v,h⟩
    refine ⟨a * embed F u, (point_mul _ _).symm, ?_⟩
    rw [inv_mul_eq_iff_eq_mul.mp h, ← mul_assoc, ← central_comm, mul_assoc,
      point_central, ← mul_assoc, ← mul_assoc, point_mul]

theorem framed_exists (x y : Vertex R F) : ∃ m, Framed hp x y m := by
  obtain ⟨a,rfl⟩ := point_surj x
  obtain ⟨b,rfl⟩ := point_surj y
  obtain ⟨d,m,u,v,h⟩ := normal_exists hp (a⁻¹ * b)
  exact ⟨m,(framed_normal hp a b m).mpr ⟨d,u,v,h⟩⟩

theorem framed_unique {x y : Vertex R F} {m l : ℕ}
    (h : Framed hp x y m) (k : Framed hp x y l) : m = l := by
  obtain ⟨a,rfl⟩ := point_surj x
  obtain ⟨b,rfl⟩ := point_surj y
  obtain ⟨_,_,_,he⟩ := (framed_normal hp a b _).mp h
  obtain ⟨_,_,_,ke⟩ := (framed_normal hp a b _).mp k
  exact (normal_unique hp he ke).2

def dist (x y : Vertex R F) : ℕ := (framed_exists hp x y).choose

def Adj (x y : Vertex R F) := dist hp x y = 1

theorem dist_eq {x y : Vertex R F} {m : ℕ} : dist hp x y = m ↔ Framed hp x y m :=
  ⟨fun e => e ▸ (framed_exists hp x y).choose_spec,
    framed_unique hp (framed_exists hp x y).choose_spec⟩

theorem dist_ray (a : G F) (m : ℕ) : dist hp (point R a) (point R (a * ray F hp m)) = m :=
  (dist_eq hp).mpr ⟨a,rfl,rfl⟩

theorem dist_cartan {a b : G F} {w : Fin 2 → ℤ} (hw : Antitone w)
    (h : Cartan π (a⁻¹ * b) w) : (dist hp (point R a) (point R b) : ℤ) = w 0 - w 1 := by
  have hle : w 1 ≤ w 0 := hw (by decide)
  let m := (w 0 - w 1).toNat
  have he : w = ![w 1 + (m : ℤ), w 1] := by
    funext i
    fin_cases i
    · change w 0 = w 1 + (m : ℤ)
      omega
    · rfl
  have hd : dist hp (point R a) (point R b) = m :=
    (dist_eq hp).mpr ((framed_normal hp _ _ _).mpr
      ⟨w 1,(normal_cartan hp _ _).mp (by rw [← he]; exact h)⟩)
  omega

theorem dist_smul (a : G F) (x y : Vertex R F) :
    dist hp (a • x) (a • y) = dist hp x y := by
  obtain ⟨g,h,k⟩ := (dist_eq hp).mp (rfl : dist hp x y = _)
  exact (dist_eq hp).mpr ⟨a * g, by rw [h,point_smul], by rw [mul_assoc, ← point_smul, ← k]⟩

theorem dist_zero (x y : Vertex R F) : dist hp x y = 0 ↔ x = y := by
  rw [dist_eq]
  constructor
  · rintro ⟨g,rfl,rfl⟩
    rw [ray_zero, mul_one]
  · rintro rfl
    obtain ⟨a,rfl⟩ := point_surj x
    exact ⟨a,rfl,by rw [ray_zero, mul_one]⟩

theorem dist_symm (x y : Vertex R F) : dist hp y x = dist hp x y := by
  obtain ⟨a,h,k⟩ := (dist_eq hp).mp (rfl : dist hp x y = _)
  refine (dist_eq hp).mpr ⟨a * ray F hp (dist hp x y) * embed F (swap R),
    by rw [point_mul]; exact k, ?_⟩
  rw [embed_swap, mul_assoc, mul_assoc, ← mul_assoc (ray F hp _), ray_flip,
    ← mul_assoc, ← central_comm, mul_assoc, point_central, ← embed_swap (R := R), point_mul]
  exact h

theorem same_ray {u : G R} {m : ℕ} :
    point R (embed F u * ray F hp m) = point R (ray F hp m) ↔
    ∃ v : G R, embed F u * ray F hp m = ray F hp m * embed F v := by
  refine ⟨fun h => ?_,fun ⟨v,e⟩ => by rw [e, point_mul]⟩
  obtain ⟨c,v,hv⟩ := point_eq.mp h.symm
  obtain ⟨d,t,rfl⟩ := unit_power hp c
  let w := GeneralLinearGroup.scalar (Fin 2) t * v
  have h1 : embed F u * ray F hp m =
      central (uniform F hp ^ d) * (embed F (1 : G R) * ray F hp m * embed F w) := by
    unfold w
    rw [hv, map_mul, map_mul (embed F), embed_central, map_one, one_mul,
      ← mul_assoc, ← mul_assoc, ← central_comm _ (ray F hp _)]
    simp only [mul_assoc]
  have h2 : embed F u * ray F hp m =
      central (uniform F hp ^ (0 : ℤ)) * (embed F u * ray F hp m * embed F (1 : G R)) := by
    rw [zpow_zero, map_one, map_one, one_mul, mul_one]
  rw [(normal_unique hp h1 h2).1, zpow_zero, map_one, map_one, one_mul, one_mul] at h1
  exact ⟨w,h1⟩

end
end Tree
end LFInfra.BruhatTits
