import Conjectures.TriangleLogSaving.Eg05.Site

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Uniform

structure Middle (S : ℕ) (I : Finset ℕ) (l h : ℕ) : Prop where
  bounds : ∀ t ∈ I, S^l ≤ t ∧ t ≤ S^h
  structureOf : ∀ t ∈ I, sideFactor (S^1000) 1 t

variable {t a b l h g j C B S : ℕ} {I : Finset ℕ}
lemma Middle.divisor (m : Middle S I l h) (ht : t ∈ I) (ha : a.Prime) (hd : a ∣ t) :
    S^1000 ≤ a := by
  have hf (i : ℕ) (hi : Large (S^1000) 1 i) (he : a ∣ i) : S^1000 ≤ a := by
    rw [(Nat.prime_dvd_prime_iff_eq ha hi.1).mp he]
    simpa only [pow_one] using hi.2
  rcases m.structureOf t ht with h|⟨i,j,hi,hj,rfl⟩
  · exact hf t h hd
  · exact (ha.dvd_mul.mp hd).elim (hf i hi) (hf j hj)

namespace Site
variable (s : Site C B)

def posSide := primeBand s.S 2520
def negSide := negative s.S s.T
def tray (j g : ℕ) (I : Finset ℕ) : Choice :=
  ⟨primeBand s.Z j,I,primeBand s.S g⟩
def menu : Menu :=
  ⟨s.tray 1 27433 s.negSide,s.tray 2 27160 s.negSide,
    s.tray 3 27410 s.posSide,s.tray 4 27130 s.posSide⟩

lemma middleNegative : Middle s.S s.negSide 2498 2500 := by
  refine ⟨fun _ ht => (s.regime.negative_mem ht).1,?_⟩
  intro t ht
  obtain ⟨_,_,_,i,j,hi,hj,h₁,h₂,_,he⟩ := s.regime.negative_mem ht
  exact Or.inr ⟨i,j,⟨hi,by simpa only [pow_one] using h₁⟩,
    ⟨hj,by rw [pow_one]; exact (s.regime.pow (by decide)).trans h₂⟩,he⟩

lemma middlePositive : Middle s.S s.posSide 2520 2521 := by
  constructor
  · intro t ht
    obtain ⟨h₁,h₂,_⟩ := mem_primeBand.mp ht
    exact ⟨h₁.le,h₂⟩
  · intro t ht
    obtain ⟨h₁,_,h₃⟩ := mem_primeBand.mp ht
    exact Or.inl ⟨h₃,by rw [pow_one]; exact (s.regime.pow (by decide)).trans h₁.le⟩

lemma hefty_prime (hp : a.Prime) (hl : s.Y ≤ a) : Large s.M (10000*B) a :=
  ⟨hp,s.yBig.le.trans (Nat.pow_le_pow_left hl _)⟩

lemma asLarge (h : Large (s.S^1000) 1 a) : Large s.M (10000*B) a := by
  have hu := h.2
  rw [pow_one] at hu
  exact s.hefty_prime h.1 (s.yS.trans ((Nat.le_pow (by decide)).trans hu))

lemma light (m : Middle s.S I l h) (hj : 1 ≤ j) (hg : 1 ≤ g) :
    Light s.M (10000*B) (s.tray j g I) := by
  constructor
  · intro a ha
    obtain ⟨h₁,_,h₃⟩ := mem_primeBand.mp ha
    exact s.hefty_prime h₃ (s.yZ.trans ((Nat.le_pow hj).trans h₁.le))
  · intro t ht
    rcases m.structureOf t ht with v|⟨i,j,hi,hj,he⟩
    · exact Or.inl (s.asLarge v)
    · exact Or.inr ⟨i,j,s.asLarge hi,s.asLarge hj,he⟩
  · intro p hp
    obtain ⟨h₁,_,h₃⟩ := mem_primeBand.mp hp
    exact s.hefty_prime h₃ (s.yS.trans ((Nat.le_pow hg).trans h₁.le))

lemma bounded : MenuBound s.M (10000*B) s.menu :=
  ⟨s.light s.middleNegative (by decide) (by decide),
   s.light s.middleNegative (by decide) (by decide),
   s.light s.middlePositive (by decide) (by decide),
   s.light s.middlePositive (by decide) (by decide)⟩

lemma u_bounds (hj : 1 ≤ j) (hj' : j ≤ 4) (ha : a ∈ primeBand s.Z j) :
    s.Z < a ∧ a ≤ s.Z^5 ∧ a.Prime :=
  ⟨(Nat.le_pow hj).trans_lt (mem_primeBand.mp ha).1,
   (mem_primeBand.mp ha).2.1.trans (Nat.pow_le_pow_right s.zp (by omega)),
   (mem_primeBand.mp ha).2.2⟩

lemma den_info (m : Middle s.S I l h) (hb : b ∈ (s.tray j g I).den) :
    s.S^(l+g) ≤ b ∧ b ≤ s.S^(h+g+1) ∧
    ∀ p : ℕ, p.Prime → p ∣ b → s.S^(min 1000 g) ≤ p := by
  obtain ⟨⟨t,u⟩,ht,rfl⟩ := mem_image.mp hb
  obtain ⟨ht,hu⟩ := mem_product.mp ht
  obtain ⟨ht₁,ht₂⟩ := m.bounds _ ht
  obtain ⟨hu₁,hu₂,hup⟩ := mem_primeBand.mp hu
  refine ⟨by rw [pow_add]; exact Nat.mul_le_mul ht₁ hu₁.le,
    by rw [add_assoc,pow_add]; exact Nat.mul_le_mul ht₂ hu₂,?_⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with hd|hd
  · exact (s.regime.pow (min_le_left ..)).trans (m.divisor ht hp hd)
  · exact (s.regime.pow (min_le_right ..)).trans (hu₁.le.trans_eq
      ((Nat.prime_dvd_prime_iff_eq hp hup).mp hd).symm)

end Site
end EG05
end
