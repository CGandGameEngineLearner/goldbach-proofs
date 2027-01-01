import Conjectures.TriangleLogSaving.Gc06.Grid
import Conjectures.TriangleLogSaving.Gc06.Ban

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

-- Row extraction follows our GR07 transference and weighted sieve.
variable {k : ℕ} {s : Ix k → ℤ} {S b : ℤ}

def RichRow (l N H r : ℕ) (c : ℝ) := ∀ (a : Bool) (P Q T J : Finset ℤ), P ⊆ window l →
  Q ⊆ window l → T ⊆ window l → J ⊆ window l → 0 ∈ P → 0 ∈ Q → Disjoint P T →
  Disjoint J Q → ∃ X : Finset ℕ, (∀ x ∈ X, viable l N H r a P Q T J x) ∧
     c*N ≤ X.card * (log N)^(P.card+Q.card) * (√(log N))^T.card

theorem getRow (u : Layout s S b) {N H r : ℕ} {c : ℝ}
    (hn : 2000 ≤ N) (hl : 1 ≤ log N) (hh : chart (spanL S) N H r)
    (hr : RichRow (spanL S) N H r c)
    (a : Bool) (O F : Finset ℤ) (p : Want s O F) (p₀ t₀ : ℕ)
    (hp : (needs s S b O F).card + (wants s b O).card ≤ p₀)
    (ht : (weak s S b O F).card ≤ t₀) :
    ∃ T : Finset ℤ, (∀ x ∈ T, propRow N (sm s r) (S*r) (high S H r) a
         (ampSet r O) (ampSet r F) x) ∧
      c*N ≤ T.card * (log N)^p₀ * (√(log N))^t₀ := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩ := arrange u p
  obtain ⟨X,hX,hc⟩ := hr a _ _ _ _ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
  refine ⟨X.image (rootAt S b r), ?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact decode u hn hh p (hX y hy)
  have inj : Function.Injective (rootAt S b r) := fun x y h => by
    unfold rootAt at h
    omega
  rw [card_image_of_injective _ inj]
  have hq : 1 ≤ √(log N) := by simpa using Real.sqrt_le_sqrt hl
  refine hc.trans ?_
  gcongr

theorem mainRows (u : Layout s S b) {N H r : ℕ} {c : ℝ}
    (hn : 2000 ≤ N) (hl : 1 ≤ log N) (hh : chart (spanL S) N H r)
    (hr : RichRow (spanL S) N H r c) :
    (∃ T : Finset ℤ, (∀ x ∈ T, propRow N (sm s r) (S*r) (high S H r)
      false {0} (full (sm s r) 3) x) ∧
      c*N ≤ T.card * (log N)^(5*2^k) * (√(log N))^(6*2^k)) ∧
    (∃ T : Finset ℤ, (∀ x ∈ T, propRow N (sm s r) (S*r) (high S H r)
      false {0} (allF (sm s r)) x) ∧
      c*N ≤ T.card * (log N)^(11*2^k)) := by
  have h0 : ({0}:Finset ℤ) ⊆ extra s := singleton_subset_iff.mpr (mem_insert_self ..)
  have sub : full s 3 ⊆ allF s := fun x hx => mem_biUnion.mpr ⟨3,mem_univ _,hx⟩
  have hw : (wants s b {0}).card ≤ 2^k := by
    unfold wants
    rw [singleton_biUnion]
    exact card_image_le.trans (seedCard u.unit).le
  have hp : (ports s S).card ≤ 2*2^k := by
    rw [two_mul,← seedCard u.unit]
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have cn (F) : (needs s S b {0} F).card ≤ (ports s S).card + F.card := by
    unfold needs
    rw [singleton_biUnion]
    exact card_image_le.trans (card_union_le ..)
  have em : ampSet (r:ℤ) {0} = {0} := by simp [ampSet]
  constructor
  · have hq := cn (full s 3)
    rw [full_card u.unit, pow_succ] at hq
    have ht : (weak s S b {0} (full s 3)).card ≤ 6*2^k := by
      unfold weak
      rw [singleton_biUnion]
      refine card_image_le.trans ?_
      rw [card_sdiff_of_subset sub,armCount u.unit,full_card u.unit,pow_succ]
      omega
    simpa only [em,lin_full] using getRow u hn hl hh hr false {0} (full s 3)
      ⟨mem_singleton_self _,h0,sub,Or.inl rfl⟩ (5*2^k) (6*2^k) (by omega) ht
  have hq := cn (allF s)
  rw [armCount u.unit] at hq
  simpa only [em,lin_all,pow_zero,mul_one] using getRow u hn hl hh hr false {0} (allF s)
    ⟨mem_singleton_self _,h0,Subset.refl _,Or.inl rfl⟩ (11*2^k) 0 (by omega) (by simp [weak])

def expAux (s : Ix k → ℤ) (S b : ℤ) :=
  (needs s S b (extra s) (allF s)).card + (wants s b (extra s)).card

theorem auxRows (u : Layout s S b) {N H r : ℕ} {c : ℝ}
    (hn : 2000 ≤ N) (hl : 1 ≤ log N) (hh : chart (spanL S) N H r)
    (hr : RichRow (spanL S) N H r c) (a : Bool) :
    ∃ T : Finset ℤ, (∀ x ∈ T, propRow N (sm s r) (S*r) (high S H r)
      a (extra (sm s r)) (allF (sm s r)) x) ∧
      c*N ≤ T.card * (log N)^(expAux s S b) := by
  simpa only [lin_extra,lin_all,pow_zero,mul_one,expAux] using
    getRow u hn hl hh hr a (extra s) (allF s)
      ⟨mem_insert_self ..,Subset.refl _,Subset.refl _,Or.inr rfl⟩ (expAux s S b) 0
      le_rfl (by rw [show weak s S b (extra s) (allF s) = ∅ from by ext; simp [weak], card_empty])
end TileC
