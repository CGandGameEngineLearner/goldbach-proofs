import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Measure
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Automorphic
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.BruhatCells

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN Function MulAction
open scoped Classical ComplexConjugate
noncomputable section
variable {A F Z : Type} [CommRing A] [Field F] {m : ℕ} {φ : F →+* A}
  {K : Subgroup (Big m A)} {U : Bool → Submodule ℂ (Big m A → ℂ)}
  {h : Big m A → ℤ} {w : Big m A → ℂ} {tw : Family (Big m A)}

abbrev gamma (φ : F →+* A) (m : ℕ) := rationals φ (m+m)
abbrev par (φ : F →+* A) (m : ℕ) := Unfold.H (gamma φ m) (Para m A)
abbrev mid (A : Type) [CommRing A] (m : ℕ) := radical A (m+m) m
abbrev pnt (φ : F →+* A) (K : Subgroup (Big m A)) := Unfold.point (gamma φ m) K (mid A m)

def related (φ : F →+* A) (K : Subgroup (Big m A)) (x y : Big m A) : Prop :=
  ∃ r : par φ m, r • Unfold.base K x ∈ orbit (mid A m) (Unfold.base K y)

lemma base_iff {G : Type} [Group G] {K : Subgroup G} {x y : G} :
    Unfold.base K x = Unfold.base K y ↔ ∃ k ∈ K, x = y*k := by
  rw [eq_comm,Unfold.base,Unfold.base,QuotientGroup.eq]
  exact ⟨fun h => ⟨_,h,(mul_inv_cancel_left _ _).symm⟩,
    by rintro ⟨k,hk,rfl⟩; rwa [inv_mul_cancel_left]⟩

lemma rel_iff (x y : Big m A) :
    related φ K x y ↔ ∃ a ∈ Para m A ⊓ gamma φ m, ∃ u ∈ mid A m, ∃ k ∈ K, a*x = u*y*k := by
  constructor
  · rintro ⟨a,u,he⟩
    exact ⟨a.val.val,a.property,u.val,u.property,base_iff.mp he.symm⟩
  · rintro ⟨a,ha,u,hu,h⟩
    exact ⟨⟨⟨a,ha.2⟩,ha⟩,⟨u,hu⟩,(base_iff.mpr h).symm⟩

lemma rel_refl (φ : F →+* A) (K : Subgroup (Big m A)) (x : Big m A) :
    related φ K x x := ⟨1,by rw [one_smul]; exact mem_orbit_self _⟩

lemma rel_symm {x y : Big m A} (h : related φ K x y) : related φ K y x := by
  obtain ⟨a,ha,u,hu,k,hk,e⟩ := (rel_iff ..).mp h
  apply (rel_iff ..).mpr
  refine ⟨a⁻¹,Subgroup.inv_mem _ ha,_,radical_normal _ (Subgroup.inv_mem _ ha.1)
    _ (Subgroup.inv_mem _ hu),k⁻¹,K.inv_mem hk,?_⟩
  rw [show x = a⁻¹ * (u*y*k) by rw [← e,inv_mul_cancel_left]]
  group

lemma rel_trans {x y z : Big m A} (h : related φ K x y) (h' : related φ K y z) :
    related φ K x z := by
  obtain ⟨a,ha,u,hu,k,hk,e⟩ := (rel_iff ..).mp h
  obtain ⟨b,hb,v,hv,l,hl,f⟩ := (rel_iff ..).mp h'
  apply (rel_iff ..).mpr
  refine ⟨b*a,Subgroup.mul_mem _ hb ha,_,Subgroup.mul_mem _ (radical_normal b hb.1 u hu) hv,
    l*k,K.mul_mem hl hk,?_⟩
  rw [mul_assoc,e,show y = b⁻¹ * (v*z*l) by rw [← f,inv_mul_cancel_left]]
  group

def mult (φ : F →+* A) (K : Subgroup (Big m A)) (g : Big m A) :=
  Unfold.multiplicity (par φ m) (pnt φ K g) (Unfold.base K g)

structure Band (φ : F →+* A) (K : Subgroup (Big m A)) where
  inside : Big m A → Prop
  left : ∀ a ∈ gamma φ m, ∀ g, inside (a*g) ↔ inside g
  right : ∀ k ∈ K, ∀ g, inside (g*k) ↔ inside g
  rad : ∀ n ∈ mid A m, ∀ g, inside (n*g) ↔ inside g
  all : ∀ g, ∃ z : Aˣ, inside (central (m+m) z * g)

namespace Band
variable (D : Band φ K)

lemma equiv {x y : Big m A} (e : related φ K x y) : D.inside x ↔ D.inside y := by
  obtain ⟨a,ha,u,hu,k,hk,h⟩ := (rel_iff ..).mp e
  rw [← D.left a ha.2 x,h,D.right k hk,D.rad u hu]

def cut (f : Big m A → ℂ) (x : Big m A ⧸ K) : ℂ :=
  if D.inside x.out then f x.out else 0

lemma cut_val {f : Big m A → ℂ} (hr : ∀ k ∈ K, ∀ g, f (g*k) = f g) (g : Big m A) :
    D.cut f (Unfold.base K g) = if D.inside g then f g else 0 := by
  obtain ⟨k,hk,e⟩ := base_iff.mp (show Unfold.base K (Unfold.base K g).out = Unfold.base K g from
    QuotientGroup.out_eq' _)
  rw [cut,e,D.right k hk,hr k hk]

lemma theta (L : Level φ K h w U) [Nontrivial A] (B : input φ K h w U tw)
    (x : space h U) (g : Big m A) :
    Unfold.theta (par φ m) (D.cut (seed w x)) (Unfold.base K g) =
      if D.inside g then B.E x g else 0 := by
  have e (a : gamma φ m) : D.cut (seed w x) (a⁻¹ • Unfold.base K g) =
      if D.inside g then seed w x (a.val⁻¹*g) else 0 := by
    change D.cut _ (Unfold.base K (a.val⁻¹*g)) = _
    rw [D.cut_val (L.properties B x).right,D.left _ (Subgroup.inv_mem _ a.property)]
  unfold Unfold.theta
  by_cases hg : D.inside g
  · rw [ite_eq_left hg]
    change _ = ConstantTerm.eisen (gamma φ m) (Para m A) (seed w x) g
    apply tsum_congr
    intro i
    exact (e i.out).trans (ite_eq_left hg)
  · rw [ite_eq_right hg]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro i
    exact (e i.out).trans (ite_eq_right hg)

lemma full (L : Level φ K h w U) [Nontrivial A] (B : input φ K h w U tw)
    (x : space h U) (he : Unfold.theta (par φ m) (D.cut (seed w x)) = 0) : B.E x = 0 := by
  funext g
  obtain ⟨z,hz⟩ := D.all g
  have e := D.theta L B x (central (m+m) z * g)
  rw [he,Pi.zero_apply,ite_eq_left hz] at e
  have v := (L.automorphic B x).2.2.1 z⁻¹ _ e.symm
  rw [← mul_assoc,← central_mul,inv_mul_cancel,central_one,one_mul] at v
  exact v

end Band
end
end Packet.Cuspidal